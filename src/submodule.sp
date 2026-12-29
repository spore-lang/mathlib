@doc.module("Submodules, images with preimages as witnesses, and the kernel criterion for injectivity.")

import finite;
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
pub fn Included[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], q: Submodule[R, s, m]
) -> Type {
    (x: m.V) -> p.contains(x) -> q.contains(x)
}

## The submodule containing all vectors.
pub fn whole[R: Type@<0>, s: semiring.Semiring[R]](m: semimodule.Left[R, s]) -> Submodule[R, s, m] {
    Submodule[R, s, m] { contains: _ => Unit, zero: (), add: (_, _, _, _) => (), scale: (_, _, _) => () }
}

## The submodule whose members are exactly the vectors equal to zero.
pub fn zero[R: Type@<0>, s: semiring.Semiring[R]](m: semimodule.Left[R, s]) -> Submodule[R, s, m] {
    Submodule[R, s, m] {
        contains: x => x ~= m.add.unit, zero: refl(m.add.unit),
        add: (_, y, hx, hy) => Id.map(t => m.add.join(t, y), hx) >> m.add.left(y) >> hy,
        scale: (a, _, h) => Id.map(t => m.scale(a, t), h) >> m.scale_zero(a)
    }
}

# Keep the membership callback fixed while the prefix grows. Passing a new callback
# into each recursive call causes a spurious purity cycle on Spore alpha.2.
fn combine_tail[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], xs: List[I], c: I -> R, v: I -> m.V,
    member: (i: I, listed: finite.Member[I, xs, i]) -> p.contains(v(i)),
    before: List[I], ys: List[I], split: xs ~= List.append(before, ys)
) -> p.contains(semimodule.combine(m, ys, c, v)) {
    match ys {
        List.Empty {} => p.zero,
        List.Item { value: let i, rest: let tail } => {
            let found = finite.Member[I, xs, i] { before: before, after: tail, split: split };
            let head = p.scale(c(i), v(i), member(i, found));
            let suffix = split >> Id.reverse(monoid.lists[I]().assoc(before, [i], tail));
            let rest = combine_tail(p, xs, c, v, member, List.append(before, [i]), tail, suffix);
            p.add(m.scale(c(i), v(i)), semimodule.combine(m, tail, c, v), head, rest)
        }
    }
}

## A finite linear combination stays inside if each listed vector belongs.
## No condition is imposed on indices outside the list.
pub fn combine[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    p: Submodule[R, s, m], xs: List[I], c: I -> R, v: I -> m.V,
    member: (i: I, listed: finite.Member[I, xs, i]) -> p.contains(v(i))
) -> p.contains(semimodule.combine(m, xs, c, v)) {
    combine_tail(p, xs, c, v, member, List[I].Empty {}, xs, refl(xs))
}

## Pulls a submodule back along `f`. Membership of `x` is membership of its image.
pub fn preimage[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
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
pub fn image[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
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
pub fn kernel[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: linear_map.Map[R, s, m, n]
) -> Submodule[R, s, m] {
    preimage(f, zero(n))
}

## The range is the image of the whole source. A witness retains an input, not just a Boolean.
pub fn range[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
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
