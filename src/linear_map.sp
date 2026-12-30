@doc.module("Linear maps of left semimodules, their arithmetic, and preservation of finite combinations.")

import finite;
import fold;
import monoid;
import ring;
import semimodule;
import semiring;

infixr:30 ">>" = Id.compose;

## Linearity of an existing function. For a function of two variables, check one argument at a time.
pub type Laws[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], f: m.V -> n.V
] {
    ## Sends the zero vector to zero, even when addition lacks cancellation.
    pub field zero: f(m.add.unit) ~= n.add.unit;
    ## Takes sums to sums.
    pub field add: (x: m.V, y: m.V) -> (f(m.add.join(x, y)) ~= n.add.join(f(x), f(y)));
    ## Preserves the left action of every scalar.
    pub field scale: (a: R, x: m.V) -> (f(m.scale(a, x)) ~= n.scale(a, f(x)));
}

## A function and its linearity proofs over a common scalar semiring.
pub type Map[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]] {
    ## Evaluates the map on a vector.
    pub field apply: m.V -> n.V;
    ## Certifies that `apply` preserves zero, sums and scalar multiplication.
    pub field laws: Laws[R, s, m, n, apply];
}

## Forgets scalar multiplication so the map can act on finite sums via `fold.map`.
pub open fn additive[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: Map[R, s, m, n]
) -> monoid.Hom[m.V, n.V, m.add, n.add] {
    monoid.Hom[m.V, n.V, m.add, n.add] { apply: f.apply, unit: f.laws.zero, join: f.laws.add }
}

## Maps a finite linear combination by keeping all coefficients and mapping the vectors.
pub fn map_combine[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](f: Map[R, s, m, n], xs: List[I], coeff: I -> R, v: I -> m.V) -> (
    f.apply(semimodule.combine(m, xs, coeff, v)) ~= semimodule.combine(n, xs, coeff, i => f.apply(v(i)))
) {
    let term = (i: I) => m.scale(coeff(i), v(i));
    fold.map(additive(f), xs, term) >>
        fold.congr(n.add, xs, i => f.apply(term(i)), i => n.scale(coeff(i), f.apply(v(i))),
            i => f.laws.scale(coeff(i), v(i)))
}

## The identity map on a left semimodule.
pub open fn identity[R: Type@<0>, s: semiring.Semiring[R]](m: semimodule.Left[R, s]) -> Map[R, s, m, m] {
    let f = (x: m.V) => x;
    Map[R, s, m, m] {
        apply: f,
        laws: Laws[R, s, m, m, f] {
            zero: refl(m.add.unit), add: (x, y) => refl(m.add.join(x, y)), scale: (a, x) => refl(m.scale(a, x))
        }
    }
}

## Composes linear maps, applying `f` first and `g` second.
pub open fn compose[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
](g: Map[R, s, n, p], f: Map[R, s, m, n]) -> Map[R, s, m, p] {
    # Keep nested coordinate readers separate from the additive proof callbacks on alpha.2.
    let apply = (x: m.V) => g.apply(f.apply(x));
    let h = monoid.compose(additive(g), additive(f));
    Map[R, s, m, p] {
        apply: apply,
        laws: Laws[R, s, m, p, apply] {
            zero: h.unit, add: h.join,
            scale: (a, x) => Id.map(g.apply, f.laws.scale(a, x)) >> g.laws.scale(a, f.apply(x))
        }
    }
}

## Adds two maps pointwise. No inverses are needed.
pub open fn add[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: Map[R, s, m, n], g: Map[R, s, m, n]
) -> Map[R, s, m, n] {
    let plus = n.add.join;
    let h = (x: m.V) => plus(f.apply(x), g.apply(x));
    Map[R, s, m, n] {
        apply: h,
        laws: Laws[R, s, m, n, h] {
            zero: Id.map(t => plus(t, g.apply(m.add.unit)), f.laws.zero) >>
                n.add.left(g.apply(m.add.unit)) >> g.laws.zero,
            add: (x, y) => Id.map(t => plus(t, g.apply(m.add.join(x, y))), f.laws.add(x, y)) >>
                Id.map(t => plus(plus(f.apply(x), f.apply(y)), t), g.laws.add(x, y)) >>
                monoid.interchange(n.add, n.comm, f.apply(x), f.apply(y), g.apply(x), g.apply(y)),
            scale: (a, x) => Id.map(t => plus(t, g.apply(m.scale(a, x))), f.laws.scale(a, x)) >>
                Id.map(t => plus(n.scale(a, f.apply(x)), t), g.laws.scale(a, x)) >>
                Id.reverse(n.scale_add(a, f.apply(x), g.apply(x)))
        }
    }
}

## Left multiplication by `a` is linear if `a` commutes with every scalar.
pub open fn scale[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], a: R, central: (b: R) -> (s.mul.join(a, b) ~= s.mul.join(b, a))
) -> Map[R, s, m, m] {
    let h = semimodule.action(m, a);
    Map[R, s, m, m] {
        apply: h.apply,
        laws: Laws[R, s, m, m, h.apply] {
            zero: h.unit, add: h.join,
            scale: (b, v) => Id.reverse(m.mul(a, b, v)) >> Id.map(t => m.scale(t, v), central(b)) >> m.mul(b, a, v)
        }
    }
}

## Negation is linear whenever the additive monoid of vectors has inverses.
pub open fn negate[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], g: monoid.Inverses[m.V, m.add]
) -> Map[R, s, m, m] {
    Map[R, s, m, m] {
        apply: g.inv,
        laws: Laws[R, s, m, m, g.inv] {
            zero: monoid.inverse_unit(g),
            add: (x, y) => monoid.inverse_product(g, x, y) >> m.comm(g.inv(y), g.inv(x)),
            scale: (a, v) => Id.reverse(monoid.map_inverse(semimodule.action(m, a), g, g, v))
        }
    }
}

## Subtracts linear maps pointwise. Only the target needs additive inverses.
pub open fn sub[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: Map[R, s, m, n], g: Map[R, s, m, n], negatives: monoid.Inverses[n.V, n.add]
) -> Map[R, s, m, n] {
    add(f, compose(negate(n, negatives), g))
}

## Sends a scalar `a` to `a` times a fixed vector. The image of one is that vector.
pub open fn extend[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], v: m.V
) -> Map[R, s, semimodule.regular(s), m] {
    let f = (a: R) => m.scale(a, v);
    Map[R, s, semimodule.regular(s), m] {
        apply: f,
        laws: Laws[R, s, semimodule.regular(s), m, f] {
            zero: m.zero_scale(v), add: (a, b) => m.add_scale(a, b, v), scale: (a, b) => m.mul(a, b, v)
        }
    }
}

## A linear map from the scalar semimodule is determined by its value at one.
pub fn unique[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    f: Map[R, s, semimodule.regular(s), m], a: R
) -> (f.apply(a) ~= extend(m, f.apply(s.mul.unit)).apply(a)) {
    Id.map(f.apply, Id.reverse(s.mul.right(a))) >> f.laws.scale(a, s.mul.unit)
}

## Sums the values of a list-indexed family of linear maps. Repeated indices contribute repeatedly.
pub open fn sum[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](xs: List[I], family: I -> Map[R, s, m, n]) -> Map[R, s, m, n] {
    let value = (x: m.V) => (i: I) => family(i).apply(x);
    let total = (x: m.V) => fold.product(n.add, xs, value(x));
    Map[R, s, m, n] {
        apply: total,
        laws: Laws[R, s, m, n, total] {
            zero: fold.congr(n.add, xs, value(m.add.unit), _ => n.add.unit, i => family(i).laws.zero) >>
                fold.unit(n.add, xs),
            add: (x, y) => fold.congr(n.add, xs, value(m.add.join(x, y)),
                i => n.add.join(value(x)(i), value(y)(i)), i => family(i).laws.add(x, y)) >>
                Id.reverse(fold.pointwise(n.add, n.comm, xs, value(x), value(y))),
            scale: (a, x) => fold.congr(n.add, xs, value(m.scale(a, x)),
                i => n.scale(a, value(x)(i)), i => family(i).laws.scale(a, x)) >>
                Id.reverse(fold.map(semimodule.action(n, a), xs, value(x)))
        }
    }
}

## The constant zero map between any two semimodules over the same scalars.
pub open fn zero[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
) -> Map[R, s, m, n] {
    let f = (_: m.V) => n.add.unit;
    Map[R, s, m, n] {
        apply: f,
        laws: Laws[R, s, m, n, f] {
            zero: refl(n.add.unit), add: (_, _) => Id.reverse(n.add.left(n.add.unit)),
            scale: (a, _) => Id.reverse(n.scale_zero(a))
        }
    }
}

## Projects a vector in a product onto its first component.
pub open fn first[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
) -> Map[R, s, semimodule.product(m, n), m] {
    let f = (v: finite.Pair[m.V, n.V]) => v.fst;
    Map[R, s, semimodule.product(m, n), m] {
        apply: f,
        laws: Laws[R, s, semimodule.product(m, n), m, f] {
            zero: refl(m.add.unit), add: (x, y) => refl(m.add.join(f(x), f(y))),
            scale: (a, x) => refl(m.scale(a, f(x)))
        }
    }
}

## Projects a vector in a product onto its second component.
pub open fn second[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
) -> Map[R, s, semimodule.product(m, n), n] {
    let f = (v: finite.Pair[m.V, n.V]) => v.snd;
    Map[R, s, semimodule.product(m, n), n] {
        apply: f,
        laws: Laws[R, s, semimodule.product(m, n), n, f] {
            zero: refl(n.add.unit), add: (x, y) => refl(n.add.join(f(x), f(y))),
            scale: (a, x) => refl(n.scale(a, f(x)))
        }
    }
}

## Pairs the outputs of two linear maps with the same source.
pub open fn pair[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
](f: Map[R, s, m, n], g: Map[R, s, m, p]) -> Map[R, s, m, semimodule.product(n, p)] {
    let q = semimodule.product(n, p);
    let h = (v: m.V) => finite.pair(f.apply(v), g.apply(v));
    Map[R, s, m, q] {
        apply: h,
        laws: Laws[R, s, m, q, h] {
            zero: finite.pair_equal(h(m.add.unit), q.add.unit, f.laws.zero, g.laws.zero),
            add: (x, y) => finite.pair_equal(h(m.add.join(x, y)), q.add.join(h(x), h(y)),
                f.laws.add(x, y), g.laws.add(x, y)),
            scale: (a, v) => finite.pair_equal(h(m.scale(a, v)), q.scale(a, h(v)),
                f.laws.scale(a, v), g.laws.scale(a, v))
        }
    }
}

## Embeds `x` as `(x, 0)` on the first coordinate axis.
pub open fn inl[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
) -> Map[R, s, m, semimodule.product(m, n)] {
    pair(identity(m), zero(m, n))
}

## Embeds `y` as `(0, y)` on the second coordinate axis.
pub open fn inr[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], n: semimodule.Left[R, s]
) -> Map[R, s, n, semimodule.product(m, n)] {
    pair(zero(n, m), identity(n))
}

## Every pair is the sum of its two axis components, even without additive cancellation.
pub fn inl_add_inr[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], n: semimodule.Left[R, s], x: finite.Pair[m.V, n.V]
) -> (semimodule.product(m, n).add.join(inl(m, n).apply(x.fst), inr(m, n).apply(x.snd)) ~= x) {
    let t = semimodule.product(m, n);
    finite.pair_equal(t.add.join(inl(m, n).apply(x.fst), inr(m, n).apply(x.snd)), x,
        m.add.right(x.fst), n.add.left(x.snd))
}

## Combines maps to the same target by sending `(x, y)` to `f(x) + g(y)`.
pub open fn copair[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
](f: Map[R, s, m, p], g: Map[R, s, n, p]) -> Map[R, s, semimodule.product(m, n), p] {
    add(compose(f, first(m, n)), compose(g, second(m, n)))
}

## Restricting `copair(f, g)` to the first axis recovers `f`.
pub fn copair_inl[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
](f: Map[R, s, m, p], g: Map[R, s, n, p], x: m.V) -> (copair(f, g).apply(inl(m, n).apply(x)) ~= f.apply(x)) {
    Id.map(t => p.add.join(f.apply(x), t), g.laws.zero) >> p.add.right(f.apply(x))
}

## Restricting `copair(f, g)` to the second axis recovers `g`.
pub fn copair_inr[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
](f: Map[R, s, m, p], g: Map[R, s, n, p], y: n.V) -> (copair(f, g).apply(inr(m, n).apply(y)) ~= g.apply(y)) {
    Id.map(t => p.add.join(t, g.apply(y)), f.laws.zero) >> p.add.left(g.apply(y))
}

## A linear map out of a product is determined pointwise by its restrictions to the two axes.
pub fn copair_unique[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
](
    f: Map[R, s, m, p], g: Map[R, s, n, p], h: Map[R, s, semimodule.product(m, n), p],
    left: (x: m.V) -> (h.apply(inl(m, n).apply(x)) ~= f.apply(x)),
    right: (y: n.V) -> (h.apply(inr(m, n).apply(y)) ~= g.apply(y)), v: finite.Pair[m.V, n.V]
) -> (h.apply(v) ~= copair(f, g).apply(v)) {
    let x = inl(m, n).apply(v.fst);
    let y = inr(m, n).apply(v.snd);
    Id.map(h.apply, Id.reverse(inl_add_inr(m, n, v))) >> h.laws.add(x, y) >>
        Id.map(t => p.add.join(t, h.apply(y)), left(v.fst)) >> Id.map(t => p.add.join(f.apply(v.fst), t), right(v.snd))
}

## The linear map from a semimodule times itself that adds the two entries.
pub open fn addition[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s]
) -> Map[R, s, semimodule.product(m, m), m] {
    copair(identity(m), identity(m))
}

## Embeds `x` as `(x, -x)`. Only the vectors need additive inverses.
pub open fn antidiagonal[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], g: monoid.Inverses[m.V, m.add]
) -> Map[R, s, m, semimodule.product(m, m)] {
    pair(identity(m), negate(m, g))
}

fn test_copair() -> Bool {
    let m = semimodule.regular(ring.integers.base);
    let h = copair(extend(m, 3), extend(m, -2));
    let v = finite.pair(-4, 7);
    if (h.apply(inl(m, m).apply(-4)) == -12, h.apply(inr(m, m).apply(7)) == -14) { h.apply(v) == -26 } else { false }
}

fn test_endomorphism() -> Bool {
    let r = ring.integers;
    let m = semimodule.regular(r.base);
    let triple = extend(m, 3);
    let twice = scale(m, 2, x => ring.int_comm(2, x));
    let h = sub(compose(triple, twice), identity(m), semimodule.negatives(r, m));
    h.apply(-4) == -20
}

fn test_extend_pair() -> Bool {
    let m = semimodule.regular(ring.integers.base);
    let v: finite.Pair[Int, Int] = extend(semimodule.product(m, m), finite.pair(2, -3)).apply(-2);
    if v.fst == -4 { v.snd == 6 } else { false }
}
