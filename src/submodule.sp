@doc.module("Submodules, images with preimages as witnesses, and the kernel criterion for injectivity.")

import finite;
import fold;
import linear_map;
import monoid;
import ring;
import semimodule;
import semiring;

infixr:30 ">>" = Id.compose;

## A predicate on vectors closed under zero, addition and left scalar multiplication.
## Membership can carry data, such as an explicit preimage.
pub type Submodule[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]] {
    ## Evidence that a vector belongs to this submodule.
    pub field contains: m.V -> Type@<0>;
    ## The zero vector belongs.
    pub field zero: contains(m.add.unit);
    ## Adding two members stays in the submodule.
    pub field add: (x: m.V, y: m.V, hx: contains(x), hy: contains(y)) -> contains(m.add.join(x, y));
    ## Any left scalar multiple of a member belongs.
    pub field scale: (a: R, x: m.V, hx: contains(x)) -> contains(m.scale(a, x));
}

## Inclusion sends every membership witness for `p` to one for `q` at the same vector.
pub open fn Included[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], q: Submodule[R, s, m]
) -> Type {
    (x: m.V) -> p.contains(x) -> q.contains(x)
}

## The submodule containing all vectors.
pub open fn whole[R: Type@<0>, s: semiring.Semiring[R]](m: semimodule.Left[R, s]) -> Submodule[R, s, m] {
    Submodule[R, s, m] { contains: _ => Unit, zero: (), add: (_, _, _, _) => (), scale: (_, _, _) => () }
}

## The submodule whose members are exactly the vectors equal to zero.
pub open fn zero[R: Type@<0>, s: semiring.Semiring[R]](m: semimodule.Left[R, s]) -> Submodule[R, s, m] {
    Submodule[R, s, m] {
        contains: x => x ~= m.add.unit, zero: refl(m.add.unit),
        add: (_, y, hx, hy) => Id.map(t => m.add.join(t, y), hx) >> m.add.left(y) >> hy,
        scale: (a, _, h) => Id.map(t => m.scale(a, t), h) >> m.scale_zero(a)
    }
}

## Membership in an intersection retains both witnesses, even when they carry different data.
pub open fn inter[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], q: Submodule[R, s, m]
) -> Submodule[R, s, m] {
    Submodule[R, s, m] {
        contains: x => finite.Pair[p.contains(x), q.contains(x)],
        zero: finite.pair(p.zero, q.zero),
        add: (x, y, hx, hy) => finite.pair(p.add(x, y, hx.fst, hy.fst), q.add(x, y, hx.snd, hy.snd)),
        scale: (a, x, h) => finite.pair(p.scale(a, x, h.fst), q.scale(a, x, h.snd))
    }
}

## A submodule lying in each of two submodules lies in their intersection.
pub fn le_inter[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], q: Submodule[R, s, m], t: Submodule[R, s, m],
    left: Included(p, q), right: Included(p, t)
) -> Included(p, inter(q, t)) {
    x => h => finite.pair(left(x)(h), right(x)(h))
}

## A decomposition of `x` into members of two submodules, not assumed unique.
pub type Summands[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], p: Submodule[R, s, m], q: Submodule[R, s, m], x: m.V
] {
    ## The component in `p`.
    pub field left: m.V;
    ## The component in `q`.
    pub field right: m.V;
    ## Membership of the left component.
    pub field in_left: p.contains(left);
    ## Membership of the right component.
    pub field in_right: q.contains(right);
    ## Adding the two components recovers the specified vector.
    pub field total: m.add.join(left, right) ~= x;
}

## The sum of two submodules. A membership witness supplies both components and their witnesses.
pub open fn sum[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], q: Submodule[R, s, m]
) -> Submodule[R, s, m] {
    let a = m.add;
    Submodule[R, s, m] {
        contains: x => Summands[R, s, m, p, q, x],
        zero: Summands[R, s, m, p, q, a.unit] {
            left: a.unit, right: a.unit, in_left: p.zero, in_right: q.zero, total: a.left(a.unit)
        },
        add: (x, y, h, k) => Summands[R, s, m, p, q, a.join(x, y)] {
            left: a.join(h.left, k.left), right: a.join(h.right, k.right),
            in_left: p.add(h.left, k.left, h.in_left, k.in_left),
            in_right: q.add(h.right, k.right, h.in_right, k.in_right),
            total: monoid.interchange(a, m.comm, h.left, k.left, h.right, k.right) >>
                Id.map(t => a.join(t, a.join(k.left, k.right)), h.total) >> Id.map(t => a.join(x, t), k.total)
        },
        scale: (b, x, h) => Summands[R, s, m, p, q, m.scale(b, x)] {
            left: m.scale(b, h.left), right: m.scale(b, h.right),
            in_left: p.scale(b, h.left, h.in_left), in_right: q.scale(b, h.right, h.in_right),
            total: Id.reverse(m.scale_add(b, h.left, h.right)) >> Id.map(t => m.scale(b, t), h.total)
        }
    }
}

## Includes `p` in the sum by taking zero on the right.
pub open fn le_sum_left[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], q: Submodule[R, s, m]
) -> Included(p, sum(p, q)) {
    x => h => Summands[R, s, m, p, q, x] {
        left: x, right: m.add.unit, in_left: h, in_right: q.zero, total: m.add.right(x)
    }
}

## Includes `q` in the sum by taking zero on the left.
pub open fn le_sum_right[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], q: Submodule[R, s, m]
) -> Included(q, sum(p, q)) {
    x => h => Summands[R, s, m, p, q, x] {
        left: m.add.unit, right: x, in_left: p.zero, in_right: h, total: m.add.left(x)
    }
}

## Every submodule containing both summands contains their sum.
pub fn sum_le[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], q: Submodule[R, s, m], t: Submodule[R, s, m],
    left: Included(p, t), right: Included(q, t)
) -> Included(sum(p, q), t) {
    x => h => Id.transport(t.contains, h.total, t.add(h.left, h.right, left(h.left)(h.in_left), right(h.right)(h.in_right)))
}

## Reverses the order of the two summands, keeping the original membership witnesses.
pub open fn swap_sum[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], q: Submodule[R, s, m]
) -> Included(sum(p, q), sum(q, p)) {
    x => h => Summands[R, s, m, q, p, x] {
        left: h.right, right: h.left, in_left: h.in_right, in_right: h.in_left,
        total: m.comm(h.right, h.left) >> h.total
    }
}

## Enlarging either submodule preserves both component vectors in a given decomposition.
pub open fn sum_mono[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], q: Submodule[R, s, m], a: Submodule[R, s, m], b: Submodule[R, s, m],
    left: Included(p, a), right: Included(q, b)
) -> Included(sum(p, q), sum(a, b)) {
    x => h => Summands[R, s, m, a, b, x] {
        left: h.left, right: h.right, in_left: left(h.left)(h.in_left),
        in_right: right(h.right)(h.in_right), total: h.total
    }
}

## A finite linear combination stays inside if each listed vector belongs.
## No condition is imposed on indices outside the list.
pub fn combine[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], xs: List[I], c: I -> R, v: I -> m.V,
    member: (i: I, listed: finite.Member[I, xs, i]) -> p.contains(v(i))
) -> p.contains(semimodule.combine(m, xs, c, v)) {
    fold.closed(m.add, p.contains, p.zero, p.add, xs, i => m.scale(c(i), v(i)),
        (i, h) => p.scale(c(i), v(i), member(i, h)))
}

## Pulls a submodule back along `f`. Membership of `x` is membership of its image.
pub open fn preimage[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: linear_map.Map[R, s, m, n], q: Submodule[R, s, n]
) -> Submodule[R, s, m] {
    Submodule[R, s, m] {
        contains: x => q.contains(f.apply(x)),
        zero: Id.transport(q.contains, Id.reverse(f.laws.zero), q.zero),
        add: (x, y, hx, hy) => Id.transport(q.contains, Id.reverse(f.laws.add(x, y)),
            q.add(f.apply(x), f.apply(y), hx, hy)),
        scale: (a, x, h) => Id.transport(q.contains, Id.reverse(f.laws.scale(a, x)), q.scale(a, f.apply(x), h))
    }
}

## The product of submodules in possibly different semimodules. Membership retains one witness per coordinate.
pub open fn product[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    p: Submodule[R, s, m], q: Submodule[R, s, n]
) -> Submodule[R, s, semimodule.product(m, n)] {
    inter(preimage(linear_map.first(m, n), p), preimage(linear_map.second(m, n), q))
}

## Membership of `y` in an image, witnessed by one input in the source submodule.
pub type Hit[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    f: linear_map.Map[R, s, m, n], p: Submodule[R, s, m], y: n.V
] {
    ## A chosen preimage of the target vector.
    pub field input: m.V;
    ## The input belongs to the specified source submodule.
    pub field inside: p.contains(input);
    ## Applying the map to the chosen input yields the specified output.
    pub field reaches: f.apply(input) ~= y;
}

## Maps a submodule forward, retaining an explicit input for every image witness.
pub open fn image[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: linear_map.Map[R, s, m, n], p: Submodule[R, s, m]
) -> Submodule[R, s, n] {
    Submodule[R, s, n] {
        contains: y => Hit[R, s, m, n, f, p, y],
        zero: Hit[R, s, m, n, f, p, n.add.unit] { input: m.add.unit, inside: p.zero, reaches: f.laws.zero },
        add: (x, y, hx, hy) => Hit[R, s, m, n, f, p, n.add.join(x, y)] {
            input: m.add.join(hx.input, hy.input),
            inside: p.add(hx.input, hy.input, hx.inside, hy.inside),
            reaches: f.laws.add(hx.input, hy.input) >>
                Id.map(t => n.add.join(t, f.apply(hy.input)), hx.reaches) >> Id.map(t => n.add.join(x, t), hy.reaches)
        },
        scale: (a, x, h) => Hit[R, s, m, n, f, p, n.scale(a, x)] {
            input: m.scale(a, h.input), inside: p.scale(a, h.input, h.inside),
            reaches: f.laws.scale(a, h.input) >> Id.map(t => n.scale(a, t), h.reaches)
        }
    }
}

## A decomposition in the sum gives a specific preimage under addition on the product.
pub open fn sum_le_image_add[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], q: Submodule[R, s, m]
) -> Included(sum(p, q), image(linear_map.addition(m), product(p, q))) {
    x => h => Hit[R, s, semimodule.product(m, m), m, linear_map.addition(m), product(p, q), x] {
        input: finite.pair(h.left, h.right), inside: finite.pair(h.in_left, h.in_right), reaches: h.total
    }
}

## Reads a decomposition from the chosen input of addition. The components need not be unique.
pub open fn image_add_le_sum[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], q: Submodule[R, s, m]
) -> Included(image(linear_map.addition(m), product(p, q)), sum(p, q)) {
    x => h => Summands[R, s, m, p, q, x] {
        left: h.input.fst, right: h.input.snd, in_left: h.inside.fst, in_right: h.inside.snd, total: h.reaches
    }
}

## Each source member gives a witness that its image lies in the image submodule.
pub fn hit[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: linear_map.Map[R, s, m, n], p: Submodule[R, s, m], x: m.V, h: p.contains(x)
) -> Hit[R, s, m, n, f, p, f.apply(x)] {
    Hit[R, s, m, n, f, p, f.apply(x)] { input: x, inside: h, reaches: refl(f.apply(x)) }
}

## To bound the image of `p` by `q`, it suffices to show that `p` lies in the preimage of `q`.
pub fn image_le[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: linear_map.Map[R, s, m, n], p: Submodule[R, s, m], q: Submodule[R, s, n],
    included: Included(p, preimage(f, q))
) -> Included(image(f, p), q) {
    y => h => Id.transport(q.contains, h.reaches, included(h.input)(h.inside))
}

## The converse of `image_le`: an image inclusion gives the corresponding preimage inclusion.
pub fn le_preimage[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: linear_map.Map[R, s, m, n], p: Submodule[R, s, m], q: Submodule[R, s, n],
    included: Included(image(f, p), q)
) -> Included(p, preimage(f, q)) {
    x => h => included(f.apply(x))(hit(f, p, x, h))
}

## The kernel of a linear map is the preimage of the zero submodule.
pub open fn kernel[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: linear_map.Map[R, s, m, n]
) -> Submodule[R, s, m] {
    preimage(f, zero(n))
}

## The range is the image of the whole source. A witness retains an input, not just a Boolean.
pub open fn range[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: linear_map.Map[R, s, m, n]
) -> Submodule[R, s, n] {
    image(f, whole(m))
}

## If applying `g` after `f` gives zero at every vector, the range of `f` lies in the kernel of `g`.
pub fn range_le_kernel[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], g: linear_map.Map[R, s, n, p],
    vanishes: (x: m.V) -> (g.apply(f.apply(x)) ~= p.add.unit)
) -> Included(range(f), kernel(g)) {
    image_le(f, whole(m), kernel(g), x => _ => vanishes(x))
}

## If the range is contained in the next kernel, the composite vanishes pointwise.
pub fn composite_zero[
    R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s], p: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], g: linear_map.Map[R, s, n, p],
    included: Included(range(f), kernel(g)), x: m.V
) -> (g.apply(f.apply(x)) ~= p.add.unit) {
    le_preimage(f, whole(m), kernel(g), included)(x)(())
}

## An injective linear map has trivial kernel, without any assumption about additive inverses.
pub fn kernel_of_injective[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: linear_map.Map[R, s, m, n], injective: (x: m.V, y: m.V, same: f.apply(x) ~= f.apply(y)) -> (x ~= y)
) -> Included(kernel(f), zero(m)) {
    x => h => injective(x, m.add.unit, h >> Id.reverse(f.laws.zero))
}

## A trivial kernel implies injectivity if source vectors have additive inverses.
## The target need not have inverses or decidable equality.
pub fn injective_of_kernel[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: linear_map.Map[R, s, m, n], g: monoid.Inverses[m.V, m.add], trivial: Included(kernel(f), zero(m)),
    x: m.V, y: m.V, same: f.apply(x) ~= f.apply(y)
) -> (x ~= y) {
    monoid.injective_of_kernel(linear_map.additive(f), g, (a, h) => trivial(a)(h), x, y, same)
}

fn test_combination_witness() -> Bool {
    let m = semimodule.regular(ring.integers.base);
    let f = linear_map.extend(m, 2);
    let x = (i: Bool) => if i { 3 } else { -4 };
    let c = (i: Bool) => if i { 2 } else { -1 };
    let h = combine(range(f), [true, false, true], c, i => f.apply(x(i)),
        (i, _) => hit(f, whole(m), x(i), ()));
    if h.input == 16 { f.apply(h.input) == 32 } else { false }
}
