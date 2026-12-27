@doc.module("Decidable equality for basic types, pairs, lists, and types related by an isomorphism.")

import finite;

infixr:30 ">>" = Id.compose;

## A Boolean equality test on `A` with proofs that equal inputs pass and every match gives an equality.
pub type Decidable[A: Type@<0>] {
    ## Tests two values for equality.
    pub field same: (A, A) -> Bool;
    ## Every value matches itself.
    pub field diagonal: (x: A) -> (same(x, x) ~= true);
    ## Turns a successful test into a proof of `x ~= y`.
    pub field reflects: (x: A, y: A) -> (same(x, y) ~= true) -> (x ~= y);
}

## Turns a proof of `x ~= y` into a successful test. This is the converse of `Decidable.reflects`.
pub fn of_equal[A: Type@<0>](d: Decidable[A], x: A, y: A, h: x ~= y) -> (d.same(x, y) ~= true) {
    Id.map(t => d.same(t, y), h) >> d.diagonal(y)
}

fn both(a: Bool, b: Bool, forward: (a ~= true) -> (b ~= true), back: (b ~= true) -> (a ~= true)) -> (a ~= b) {
    match a {
        Bool.True {} => Id.reverse(forward(refl(true))),
        Bool.False {} => match b {
            Bool.True {} => back(refl(true)),
            Bool.False {} => refl(false)
        }
    }
}

## A certified equality test gives the same answer in either order.
pub fn symmetric[A: Type@<0>](d: Decidable[A], x: A, y: A) -> (d.same(x, y) ~= d.same(y, x)) {
    both(d.same(x, y), d.same(y, x),
        h => of_equal(d, y, x, Id.reverse(d.reflects(x, y)(h))),
        h => of_equal(d, x, y, Id.reverse(d.reflects(y, x)(h))))
}

## Equality on `Empty`, where there are no values to compare.
pub static empty = Decidable[Empty] {
    same: (x, _) => match x {},
    diagonal: x => match x {},
    reflects: (x, _) => match x {}
};

## Equality on `Unit`. Every pair of inputs matches.
pub open static unit = Decidable[Unit] {
    same: (_, _) => true, diagonal: _ => refl(true),
    reflects: (x, y) => _ => match x { Unit {} => match y { Unit {} => refl(()) } }
};

open fn same_bit(x: Bool, y: Bool) -> Bool {
    if x { y } else { if y { false } else { true } }
}

## Boolean equality: two bits match exactly when they have the same truth value.
pub open static bits = Decidable[Bool] {
    same: same_bit,
    diagonal: x => match x { Bool.True {} => refl(true), Bool.False {} => refl(true) },
    reflects: (x, y) => match x {
        Bool.True {} => h => Id.reverse(h),
        Bool.False {} => match y {
            Bool.True {} => h => h,
            Bool.False {} => _ => refl(false)
        }
    }
};

fn impossible[A: Type@<0>](bad: false ~= true) -> A {
    Id.transport[Bool, false, true](b => if b { A } else { Unit }, bad, ())
}

## Splits on decidable equality, supplying an equation on a hit and a refutation on a miss.
pub fn by_cases[A: Type@<0>, B: Type@<0>](
    d: Decidable[A], x: A, y: A, yes: (x ~= y) -> B, no: ((x ~= y) -> Empty) -> B
) -> B {
    let decide = (b: Bool, h: d.same(x, y) ~= b) => match b {
        Bool.True {} => yes(d.reflects(x, y)(h)),
        Bool.False {} => no(p => impossible(Id.reverse(h) >> of_equal(d, x, y, p)))
    };
    decide(d.same(x, y), refl(d.same(x, y)))
}

fn same_nat(x: Nat, y: Nat, h: Nat.same(x, y) ~= true) -> (x ~= y) {
    match x {
        Nat.Zero {} => match y {
            Nat.Zero {} => refl(finite.zero),
            Nat.Succ { ... } => impossible(h)
        },
        Nat.Succ { previous: let a } => match y {
            Nat.Zero {} => impossible(h),
            Nat.Succ { previous: let b } => Id.map(finite.next, same_nat(a, b, h))
        }
    }
}

## Decides equality of natural numbers using `Nat.same`.
pub static naturals = Decidable[Nat] {
    same: Nat.same,
    diagonal: x => Nat.induct(n => Nat.same(n, n) ~= true, refl(true), (_, ih) => ih, x),
    reflects: (x, y) => h => same_nat(x, y, h)
};

## Decides equality using `Int.same`. Opposite signs never match.
pub static integers = Decidable[Int] {
    same: Int.same,
    diagonal: x => Int.induct(z => Int.same(z, z) ~= true, naturals.diagonal, naturals.diagonal, x),
    reflects: (x, y) => Int.induct(a => (Int.same(a, y) ~= true) -> (a ~= y),
        a => Int.induct(b => (Int.same(Int.of_nat(a), b) ~= true) -> (Int.of_nat(a) ~= b),
            b => h => Id.map(Int.of_nat, same_nat(a, b, h)), _ => h => impossible(h), y),
        a => Int.induct(b => (Int.same(Int.neg_succ(a), b) ~= true) -> (Int.neg_succ(a) ~= b),
            _ => h => impossible(h), b => h => Id.map(Int.neg_succ, Id.reverse(same_nat(b, a, h))), y), x)
};

## Compares values of `A` by comparing their images in `B` under the isomorphism `e`.
pub fn pull[A: Type@<0>, B: Type@<0>](e: finite.Iso[A, B], d: Decidable[B]) -> Decidable[A] {
    Decidable[A] {
        same: (x, y) => d.same(e.pack(x), e.pack(y)),
        diagonal: x => d.diagonal(e.pack(x)),
        reflects: (x, y) => h => Id.reverse(e.restore(x)) >>
            Id.map(e.open, d.reflects(e.pack(x), e.pack(y))(h)) >> e.restore(y)
    }
}

fn split(x: Bool, y: Bool, hit: (if x { y } else { false }) ~= true) -> (: x ~= true, : y ~= true) {
    match x {
        Bool.True {} => (refl(true), hit),
        Bool.False {} => impossible(hit)
    }
}

## Two pairs match exactly when both corresponding components match.
pub fn product[A: Type@<0>, B: Type@<0>](
    a: Decidable[A], b: Decidable[B]
) -> Decidable[finite.Pair[A, B]] {
    Decidable[finite.Pair[A, B]] {
        same: (x, y) => if a.same(x.fst, y.fst) { b.same(x.snd, y.snd) } else { false },
        diagonal: x => Id.map(t => if t { b.same(x.snd, x.snd) } else { false }, a.diagonal(x.fst)) >>
            b.diagonal(x.snd),
        reflects: (x, y) => h => {
            let (let l, let r) = split(a.same(x.fst, y.fst), b.same(x.snd, y.snd), h);
            finite.pair_equal(x, y, a.reflects(x.fst, y.fst)(l), b.reflects(x.snd, y.snd)(r))
        }
    }
}

## Compares indices within their own side of a disjoint union. Opposite sides never match.
pub open fn either[A: Type@<0>, B: Type@<0>](
    a: Decidable[A], b: Decidable[B]
) -> Decidable[Either[A, B]] {
    let same = (i: Either[A, B], j: Either[A, B]) => match i {
        Either.Left { value: let x } => match j {
            Either.Left { value: let y } => a.same(x, y),
            Either.Right { ... } => false
        },
        Either.Right { value: let x } => match j {
            Either.Left { ... } => false,
            Either.Right { value: let y } => b.same(x, y)
        }
    };
    Decidable[Either[A, B]] {
        same: same,
        diagonal: i => match i {
            Either.Left { value: let x } => a.diagonal(x),
            Either.Right { value: let y } => b.diagonal(y)
        },
        reflects: (i, j) => h => match i {
            Either.Left { value: let x } => match j {
                Either.Left { value: let y } => Id.map(finite.left[A, B], a.reflects(x, y)(h)),
                Either.Right { ... } => impossible(h)
            },
            Either.Right { value: let x } => match j {
                Either.Left { ... } => impossible(h),
                Either.Right { value: let y } => Id.map(finite.right[A, B], b.reflects(x, y)(h))
            }
        }
    }
}

fn decision(b: Bool) -> Either[b ~= true, b ~= false] {
    match b {
        Bool.True {} => finite.left[true ~= true, true ~= false](refl(true)),
        Bool.False {} => finite.right[false ~= true, false ~= false](refl(false))
    }
}

## Locates an index in a complete enumeration by comparing it with the listed entries.
pub fn member[A: Type@<0>](d: Decidable[A], xs: finite.Enumeration[A], j: A) -> finite.Member[A, xs.rows, j] {
    let p = (i: A) => d.same(i, j);
    let locate = List.induct[A](ys => (finite.count(ys, p) ~= finite.one) -> finite.Member[A, ys, j],
        h => impossible(Id.map(n => finite.one <= n, h)),
        (i, tail, ih) => h => {
            let n = finite.count(tail, p);
            let take = (b: Bool) => if b { finite.next(n) } else { n };
            match decision(p(i)) {
                Either.Left { value: let eq } => Id.transport(x => finite.Member[A, List[A].Item { value: i, rest: tail }, x],
                    d.reflects(i, j)(eq), finite.here(i, tail)),
                Either.Right { value: let eq } => finite.later(i, ih(Id.map(take, Id.reverse(eq)) >> h))
            }
        }, xs.rows);
    locate(xs.once(j, p, d.diagonal(j), i => d.reflects(i, j)))
}

fn same_list[A: Type@<0>](d: Decidable[A], xs: List[A], ys: List[A]) -> Bool {
    match xs {
        List.Empty {} => match ys { List.Empty {} => true, List.Item { ... } => false },
        List.Item { value: let x, rest: let tail } => match ys {
            List.Empty {} => false,
            List.Item { value: let y, rest: let rest } => if d.same(x, y) { same_list(d, tail, rest) } else { false }
        }
    }
}

fn list_equal[A: Type@<0>](
    d: Decidable[A], xs: List[A], ys: List[A], h: same_list(d, xs, ys) ~= true
) -> (xs ~= ys) {
    match xs {
        List.Empty {} => match ys {
            List.Empty {} => refl(List[A].Empty {}),
            List.Item { ... } => impossible(h)
        },
        List.Item { value: let x, rest: let tail } => match ys {
            List.Empty {} => impossible(h),
            List.Item { value: let y, rest: let rest } => {
                let (let head, let more) = split(d.same(x, y), same_list(d, tail, rest), h);
                Id.map(a => List[A].Item { value: a, rest: tail }, d.reflects(x, y)(head)) >>
                    Id.map(t => List[A].Item { value: y, rest: t }, list_equal(d, tail, rest, more))
            }
        }
    }
}

## Compares lists element by element. Both length and order matter; duplicates are not removed.
pub fn lists[A: Type@<0>](d: Decidable[A]) -> Decidable[List[A]] {
    Decidable[List[A]] {
        same: (xs, ys) => same_list(d, xs, ys),
        diagonal: xs => List.induct[A](ys => same_list(d, ys, ys) ~= true, refl(true),
            (x, tail, ih) => Id.map(b => if b { same_list(d, tail, tail) } else { false }, d.diagonal(x)) >> ih, xs),
        reflects: (xs, ys) => h => list_equal(d, xs, ys, h)
    }
}

fn test_prefixes() -> Bool {
    let eq = lists(bits).same;
    if eq([true], [true, false]) { false } else { if eq([true, true], [true]) { false } else { eq([], []) } }
}

fn test_both_components() -> Bool {
    let d = product(bits, bits);
    let x = finite.pair(true, false);
    if d.same(x, finite.pair(false, false)) { false } else {
        if d.same(x, finite.pair(true, true)) { false } else { d.same(x, x) }
    }
}

fn test_signed_indices() -> Bool {
    let d = integers.same;
    if d(0, -1) { false } else { if d(-3, 3) { false } else { d(-3, -3) } }
}

fn test_transport() -> Bool {
    let e = finite.Iso[Bool, finite.Pair[Bool, Unit]] {
        pack: x => finite.pair(x, ()), open: p => p.fst,
        restore: x => refl(x),
        total: p => finite.pair_equal(finite.pair(p.fst, ()), p, refl(p.fst), unit.reflects((), p.snd)(refl(true)))
    };
    let d = pull(e, product(bits, unit));
    if d.same(true, false) { false } else { d.same(false, false) }
}

fn test_disjoint_tags() -> Bool {
    let d = either(bits, bits);
    let a = finite.left[Bool, Bool](true);
    let b = finite.right[Bool, Bool](true);
    if d.same(a, b) { false } else { d.same(b, b) }
}

fn test_member() -> Bool {
    let h = member(bits, finite.bits, true);
    if finite.size(h.before) == finite.one { finite.size(h.after) == finite.zero } else { false }
}
