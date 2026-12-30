@doc.module("Bases for the kernel and image of addition on a product of submodules, and Grassmann’s dimension formula.")

import coordinates;
import dimension;
import direct_sum;
import equality;
import finite;
import fold;
import linear_map;
import measure;
import monoid;
import rank_nullity;
import ring;
import semimodule;
import semiring;
import span;
import submodule;

infixr:30 ">>" = Id.compose;

## The antidiagonal sends the intersection into the kernel of addition on the product.
## Only `q` needs to be closed under vector negation, since only the second component changes sign.
pub fn antidiagonal_le_kernel[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m],
    g: monoid.Inverses[m.V, m.add], closed: (x: m.V) -> q.contains(x) -> q.contains(g.inv(x))
) -> submodule.Included(submodule.image(linear_map.antidiagonal(m, g), submodule.inter(p, q)),
    submodule.inter(submodule.product(p, q), submodule.kernel(linear_map.addition(m)))) {
        let k = submodule.inter(submodule.product(p, q), submodule.kernel(linear_map.addition(m)));
        submodule.image_le(linear_map.antidiagonal(m, g), submodule.inter(p, q), k,
            x => h => finite.pair(finite.pair(h.fst, closed(x)(h.snd)), monoid.right_inverse(g, x)))
    }

## A pair in the restricted kernel has the form `(x, -x)` for `x` in the intersection.
## The first coordinate supplies the preimage and keeps its membership witness in `p`.
## The witness in `q` comes from applying `closed` to the second coordinate and transporting the result to `x`.
pub fn kernel_le_antidiagonal[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m],
    g: monoid.Inverses[m.V, m.add], closed: (x: m.V) -> q.contains(x) -> q.contains(g.inv(x))
) -> submodule.Included(submodule.inter(submodule.product(p, q), submodule.kernel(linear_map.addition(m))),
    submodule.image(linear_map.antidiagonal(m, g), submodule.inter(p, q))) {
        let f = linear_map.antidiagonal(m, g);
        (x: finite.Pair[m.V, m.V]) => h => {
            let second = monoid.inverse_unique(g, x.fst, x.snd, h.snd);
            let first = monoid.inverse_unique(g, x.snd, x.fst, m.comm(x.snd, x.fst) >> h.snd);
            let member = Id.transport(q.contains, Id.reverse(first), closed(x.snd)(h.fst.snd));
            submodule.Hit[R, s, m, semimodule.product(m, m), f, submodule.inter(p, q), x] {
                input: x.fst, inside: finite.pair(h.fst.fst, member),
                reaches: finite.pair_equal(f.apply(x.fst), x, refl(x.fst), Id.reverse(second))
            }
        }
    }

## Maps a basis of the intersection to a basis of the restricted kernel by the antidiagonal.
## It keeps the indices of `b` and pairs each vector with its negative. No scalar negatives are needed.
pub open fn kernel_basis[K: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m],
    g: monoid.Inverses[m.V, m.add], closed: (x: m.V) -> q.contains(x) -> q.contains(g.inv(x)),
    b: span.BasisOf[K, R, s, m, submodule.inter(p, q)]
) -> span.BasisOf[K, R, s, semimodule.product(m, m),
    submodule.inter(submodule.product(p, q), submodule.kernel(linear_map.addition(m)))] {
        let f = linear_map.antidiagonal(m, g);
        let a = span.image_basis(f, (x, y, same) => Id.map(z => z.fst, same), b);
        let k = submodule.inter(submodule.product(p, q), submodule.kernel(linear_map.addition(m)));
        span.transfer(a, k, antidiagonal_le_kernel(p, q, g, closed), kernel_le_antidiagonal(p, q, g, closed))
    }

## Views a basis of the sum as a basis of the image of addition on the product.
## The indices and vectors of `b` stay unchanged. Its decompositions supply the preimages.
pub open fn image_basis[L: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m],
    b: span.BasisOf[L, R, s, m, submodule.sum(p, q)]
) -> span.BasisOf[L, R, s, m, submodule.image(linear_map.addition(m), submodule.product(p, q))] {
    span.transfer(b, submodule.image(linear_map.addition(m), submodule.product(p, q)),
        submodule.sum_le_image_add(p, q), submodule.image_add_le_sum(p, q))
}

## The stored image witness is exactly the one obtained from the supplied decomposition at `j`.
## This identifies the chosen preimage even when other decompositions exist.
pub fn image_basis_member[L: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: submodule.Submodule[R, s, m], q: submodule.Submodule[R, s, m],
    b: span.BasisOf[L, R, s, m, submodule.sum(p, q)], j: L
) -> (image_basis(p, q, b).member(j) ~= submodule.sum_le_image_add(p, q)(b.vector(j))(b.member(j))) {
    span.transfer_member(b, submodule.image(linear_map.addition(m), submodule.product(p, q)),
        submodule.sum_le_image_add(p, q), submodule.image_add_le_sum(p, q), j)
}

## Constructs a basis of `p × q` from bases of the intersection and the sum alone.
## The indices are `finite.either(meet.indices, total.indices)`. Left tags give antidiagonal vectors.
## Right tags give the decompositions stored in the sum basis.
## Multiplication need not commute, and neither factor needs a supplied basis.
pub open fn adapted_basis[K: Type@<0>, L: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base],
    p: submodule.Submodule[R, r.base, m], q: submodule.Submodule[R, r.base, m],
    meet: span.BasisOf[K, R, r.base, m, submodule.inter(p, q)],
    total: span.BasisOf[L, R, r.base, m, submodule.sum(p, q)]
) -> span.BasisOf[Either[K, L], R, r.base, semimodule.product(m, m), submodule.product(p, q)] {
    rank_nullity.restricted_basis(r, semimodule.product(m, m), m, linear_map.addition(m),
        submodule.product(p, q), kernel_basis(p, q, semimodule.negatives(r, m),
            x => h => q.scale(r.negatives.inv(r.base.mul.unit), x, h), meet), image_basis(p, q, total))
}

## The left vector at `i` pairs the intersection basis vector with its additive inverse.
pub fn adapted_left[K: Type@<0>, L: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base],
    p: submodule.Submodule[R, r.base, m], q: submodule.Submodule[R, r.base, m],
    meet: span.BasisOf[K, R, r.base, m, submodule.inter(p, q)],
    total: span.BasisOf[L, R, r.base, m, submodule.sum(p, q)], i: K
) -> (adapted_basis(r, m, p, q, meet, total).vector(finite.left[K, L](i)) ~=
    finite.pair(meet.vector(i), semimodule.negatives(r, m).inv(meet.vector(i)))) {
        refl(finite.pair(meet.vector(i), semimodule.negatives(r, m).inv(meet.vector(i))))
    }

## The right vector at `j` is the exact pair chosen for the sum basis, even when the decomposition is nonunique.
pub fn adapted_right[K: Type@<0>, L: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base],
    p: submodule.Submodule[R, r.base, m], q: submodule.Submodule[R, r.base, m],
    meet: span.BasisOf[K, R, r.base, m, submodule.inter(p, q)],
    total: span.BasisOf[L, R, r.base, m, submodule.sum(p, q)], j: L
) -> (adapted_basis(r, m, p, q, meet, total).vector(finite.right[K, L](j)) ~=
    finite.pair(total.member(j).left, total.member(j).right)) {
        Id.map(t => t.input, image_basis_member(p, q, total, j))
    }

## Over a nontrivial commutative ring, an independent family in the sum of two spans
## has at most as many vectors as the two generating families together.
## No bases are needed. Only the independent family needs decidable index equality.
pub fn independent_le_sum[I: Type@<0>, J: Type@<0>, K: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base], xs: finite.Enumeration[I], ys: finite.Enumeration[J], u: I -> m.V, v: J -> m.V,
    d: equality.Decidable[K], zs: finite.Enumeration[K], w: K -> m.V, independent: span.Independent(m, zs, w),
    inside: (k: K) -> submodule.sum(span.generated(m, xs, u), span.generated(m, ys, v)).contains(w(k))
) -> measure.at_most(finite.size(zs.rows), finite.size(ys.rows) + finite.size(xs.rows)) {
    let indices = finite.either(xs, ys);
    let vectors = finite.concat(u, v);
    # As in dimension.submodule_le, give elimination a fixed table of expansions.
    let expand = fold.tabulate(zs, d, k => span.Expression[Either[I, J], R, r.base, m, indices, vectors, w(k)], k => {
        let h = inside(k);
        span.concat(h.in_left, h.in_right, h.total)
    });
    Id.map(n => finite.size(zs.rows) <= n, Id.reverse(finite.either_size(xs, ys))) >>
        dimension.independent_le_generators(r, comm, distinct, m, d, zs, w, independent,
            indices.rows, vectors, (k, i) => expand(k).coeff(i), k => expand(k).expands)
}

## Grassmann’s formula gives `dim(p + q) + dim(p ∩ q) = dim(q) + dim(p)` for the supplied basis sizes.
## Supply all four finite bases over a nontrivial commutative ring. Neither a direct sum nor an ambient basis is required.
pub fn formula[I: Type@<0>, J: Type@<0>, K: Type@<0>, L: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], comm: monoid.Commutative(r.base.mul), distinct: (r.base.mul.unit ~= r.base.add.unit) -> Empty,
    m: semimodule.Left[R, r.base],
    p: submodule.Submodule[R, r.base, m], q: submodule.Submodule[R, r.base, m],
    b: span.BasisOf[I, R, r.base, m, p], c: span.BasisOf[J, R, r.base, m, q],
    meet: span.BasisOf[K, R, r.base, m, submodule.inter(p, q)],
    total: span.BasisOf[L, R, r.base, m, submodule.sum(p, q)]
) -> (finite.size(total.indices.rows) + finite.size(meet.indices.rows) ~=
    finite.size(c.indices.rows) + finite.size(b.indices.rows)) {
        Id.reverse(finite.either_size(meet.indices, total.indices)) >>
            dimension.submodule_size_eq(r, comm, distinct, semimodule.product(m, m), submodule.product(p, q),
                adapted_basis(r, m, p, q, meet, total), direct_sum.product_basis(b, c)) >>
            finite.either_size(b.indices, c.indices)
    }

fn test_adapted_basis() -> Bool {
    let r = ring.integers;
    let m = semimodule.regular(r.base);
    let p = submodule.whole(m);
    let a = span.whole_basis(coordinates.regular(r.base));
    let meet = span.transfer(a, submodule.inter(p, p), _ => _ => finite.pair((), ()), _ => _ => ());
    let total = span.transfer(a, submodule.sum(p, p), submodule.le_sum_right(p, p), _ => _ => ());
    let lift = image_basis(p, p, total).member(()).input;
    let b = adapted_basis(r, m, p, p, meet, total);
    let e = b.express(finite.pair(-3, 8), finite.pair((), ()));
    let i = finite.left[Unit, Unit](());
    let j = finite.right[Unit, Unit](());
    let x = e.coeff(i);
    let y = e.coeff(j);
    let coeff = finite.concat((_: Unit) => x, (_: Unit) => y);
    let rebuilt = semimodule.combine(semimodule.product(m, m), b.indices.rows, coeff, b.vector);
    if (lift.fst == 0, lift.snd == 1, b.vector(i).snd == -1, b.vector(j).snd == 1, x == -3, y == 5, rebuilt.fst == -3) {
        rebuilt.snd == 8
    } else { false }
}
