@doc.module("Linear lifts through a map with a finite image basis, and complementary projections on the source.")

import coordinates;
import finite;
import linear_map;
import monoid;
import ring;
import semimodule;
import semiring;
import span;
import submodule;

infixr:30 ">>" = Id.compose;

## Reads one preimage in `p` for each image basis vector, using its membership witness.
pub open fn preimages[
    J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m],
    c: span.BasisOf[J, R, s, n, submodule.image(f, p)]
) -> J -> m.V {
    j => c.member(j).input
}

## Applying `f` to a combination of the chosen preimages preserves its coefficients in the image basis.
pub fn map_preimages[
    J: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m],
    c: span.BasisOf[J, R, s, n, submodule.image(f, p)], d: J -> R
) -> (f.apply(semimodule.combine(m, c.indices.rows, d, preimages(f, p, c))) ~=
    semimodule.combine(n, c.indices.rows, d, c.vector)) {
        let v = preimages(f, p, c);
        linear_map.map_combine(f, c.indices.rows, d, v) >>
            semimodule.combine_congr(n, c.indices.rows, d, j => f.apply(v(j)), c.vector, j => c.member(j).reaches)
    }

## The preimages selected by an image basis form a basis of their own span.
## Applying `f` detects all coefficients even if `f` is not injective on the source.
pub open fn preimages_basis[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m], c: span.BasisOf[I, R, s, n, submodule.image(f, p)]
) -> span.BasisOf[I, R, s, m, span.generated(m, c.indices, preimages(f, p, c))] {
    span.generated_basis(m, c.indices, c.equal, preimages(f, p, c),
        (a, b, same, i) => c.independent(a, b, Id.reverse(map_preimages(f, p, c, a)) >>
            Id.map(f.apply, same) >> map_preimages(f, p, c, b), i))
}

# A basis of any submodule containing the values of g suffices. Taking the witnesses
# and target family last keeps alpha.3 from specializing the proof for each callback.
fn recombine[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], n: semimodule.Left[R, s], k: semimodule.Left[R, s],
    p: submodule.Submodule[R, s, n]
](
    c: span.BasisOf[I, R, s, n, p], g: linear_map.Map[R, s, k, n], m: semimodule.Left[R, s]
) -> ((x: k.V) -> p.contains(g.apply(x)), I -> m.V) -> linear_map.Map[R, s, k, m] {
    (inside, v) => {
        let e = (x: k.V) => c.express(g.apply(x), inside(x));
        let read = (i: I) => span.pull_coord(g, c.indices, c.vector, e, c.independent, i);
        let xs = c.indices.rows;
        let calc = (x: k.V) => semimodule.combine(m, xs, e(x).coeff, v);
        linear_map.Map[R, s, k, m] {
            apply: calc,
            laws: linear_map.Laws[R, s, k, m, calc] {
                zero: semimodule.combine_coeff_congr(m, xs, e(k.add.unit).coeff, _ => s.add.unit, v,
                    i => read(i).laws.zero) >> semimodule.combine_zero(m, xs, v),
                add: (x, y) => semimodule.combine_coeff_congr(m, xs, e(k.add.join(x, y)).coeff,
                    i => s.add.join(e(x).coeff(i), e(y).coeff(i)), v, i => read(i).laws.add(x, y)) >>
                    semimodule.combine_add(m, xs, e(x).coeff, e(y).coeff, v),
                scale: (a, x) => semimodule.combine_coeff_congr(m, xs, e(k.scale(a, x)).coeff,
                    i => s.mul.join(a, e(x).coeff(i)), v, i => read(i).laws.scale(a, x)) >>
                    Id.reverse(semimodule.scale_combine(m, a, xs, e(x).coeff, v))
            }
        }
    }
}

## Lifts `g` through `f` with values in `p`. The supplied preimages of individual outputs need not be linear.
## The lift combines the fixed preimages of the image basis vectors instead.
pub fn lift[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    k: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m],
    c: span.BasisOf[I, R, s, n, submodule.image(f, p)], g: linear_map.Map[R, s, k, n],
    inside: (x: k.V) -> submodule.image(f, p).contains(g.apply(x))
) -> linear_map.Map[R, s, k, m] {
    recombine(c, g, m)(inside, preimages(f, p, c))
}

## The lift stays inside the specified source submodule.
pub fn lift_inside[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    k: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m],
    c: span.BasisOf[I, R, s, n, submodule.image(f, p)], g: linear_map.Map[R, s, k, n],
    inside: (x: k.V) -> submodule.image(f, p).contains(g.apply(x)), x: k.V
) -> p.contains(lift(f, p, c, g, inside).apply(x)) {
    let e = c.express(g.apply(x), inside(x));
    submodule.combine(p, c.indices.rows, e.coeff, preimages(f, p, c), (i, _) => c.member(i).inside)
}

## Applying `f` after the lift recovers `g` at every input.
pub fn map_lift[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    k: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m],
    c: span.BasisOf[I, R, s, n, submodule.image(f, p)], g: linear_map.Map[R, s, k, n],
    inside: (x: k.V) -> submodule.image(f, p).contains(g.apply(x)), x: k.V
) -> (f.apply(lift(f, p, c, g, inside).apply(x)) ~= g.apply(x)) {
    let e = c.express(g.apply(x), inside(x));
    map_preimages(f, p, c, e.coeff) >> e.expands
}

## Each value of `lift` lies in the span of the chosen preimages, even for an empty image basis.
pub fn lift_span[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    k: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m],
    c: span.BasisOf[I, R, s, n, submodule.image(f, p)], g: linear_map.Map[R, s, k, n],
    inside: (x: k.V) -> submodule.image(f, p).contains(g.apply(x)), x: k.V
) -> span.generated(m, c.indices, preimages(f, p, c)).contains(lift(f, p, c, g, inside).apply(x)) {
    let v = preimages(f, p, c);
    let y = lift(f, p, c, g, inside).apply(x);
    span.Expression[I, R, s, m, c.indices, v, y] {
        coeff: c.express(g.apply(x), inside(x)).coeff, expands: refl(y)
    }
}

## The lift is unique among preimages in the span of the selected vectors, not necessarily in all of `p`.
pub fn lift_unique[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    k: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m],
    c: span.BasisOf[I, R, s, n, submodule.image(f, p)], g: linear_map.Map[R, s, k, n],
    inside: (x: k.V) -> submodule.image(f, p).contains(g.apply(x)), x: k.V, y: m.V,
    h: span.generated(m, c.indices, preimages(f, p, c)).contains(y), same: f.apply(y) ~= g.apply(x)
) -> (lift(f, p, c, g, inside).apply(x) ~= y) {
    let a = c.express(g.apply(x), inside(x));
    let eq = Id.reverse(map_preimages(f, p, c, h.coeff)) >> Id.map(f.apply, h.expands) >> same;
    semimodule.combine_coeff_congr(m, c.indices.rows, a.coeff, h.coeff, preimages(f, p, c),
        i => c.independent(a.coeff, h.coeff, a.expands >> Id.reverse(eq), i)) >> h.expands
}

## With the image basis and its preimages fixed, equal outputs lift to the same vector.
## The inputs and the pointwise membership witnesses may differ.
pub fn lift_eq[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    k: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m],
    c: span.BasisOf[I, R, s, n, submodule.image(f, p)], g: linear_map.Map[R, s, k, n],
    inside: (x: k.V) -> submodule.image(f, p).contains(g.apply(x)),
    other: (x: k.V) -> submodule.image(f, p).contains(g.apply(x)), x: k.V, y: k.V, same: g.apply(x) ~= g.apply(y)
) -> (lift(f, p, c, g, inside).apply(x) ~= lift(f, p, c, g, other).apply(y)) {
    lift_unique(f, p, c, g, inside, x, lift(f, p, c, g, other).apply(y), lift_span(f, p, c, g, other, y),
        map_lift(f, p, c, g, other, y) >> Id.reverse(same))
}

## At an image basis vector, the lift uses its chosen preimage, not the pointwise witness.
pub fn lift_at[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    k: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m],
    c: span.BasisOf[I, R, s, n, submodule.image(f, p)], g: linear_map.Map[R, s, k, n],
    inside: (x: k.V) -> submodule.image(f, p).contains(g.apply(x)), x: k.V, i: I, same: g.apply(x) ~= c.vector(i)
) -> (lift(f, p, c, g, inside).apply(x) ~= c.member(i).input) {
    lift_unique(f, p, c, g, inside, x, c.member(i).input,
        span.generator(m, c.indices, c.equal, preimages(f, p, c), i), c.member(i).reaches >> Id.reverse(same))
}

fn witness[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]](
    f: linear_map.Map[R, s, m, n]
) -> (x: m.V) -> submodule.range(f).contains(f.apply(x)) {
    x => submodule.hit(f, submodule.whole(m), x, ())
}

## Linearly selects a representative in each nonempty fiber of `f`. Only the range needs a basis.
## The choice depends on the preimages stored in that basis.
pub fn representative[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], c: span.BasisOf[I, R, s, n, submodule.range(f)]
) -> linear_map.Map[R, s, m, m] {
    lift(f, submodule.whole(m), c, f, witness(f))
}

## A representative has the same image as the original vector.
pub fn map_representative[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], c: span.BasisOf[I, R, s, n, submodule.range(f)], x: m.V
) -> (f.apply(representative(f, c).apply(x)) ~= f.apply(x)) {
    map_lift(f, submodule.whole(m), c, f, witness(f), x)
}

## The representative lies in the span of the chosen preimages. This is the second summand in `decompose_unique`.
pub fn representative_span[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], c: span.BasisOf[I, R, s, n, submodule.range(f)], x: m.V
) -> span.generated(m, c.indices, preimages(f, submodule.whole(m), c)).contains(representative(f, c).apply(x)) {
    lift_span(f, submodule.whole(m), c, f, witness(f), x)
}

## Every combination of the chosen preimages is its own representative.
pub fn fixes_span[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], c: span.BasisOf[I, R, s, n, submodule.range(f)], x: m.V,
    inside: span.generated(m, c.indices, preimages(f, submodule.whole(m), c)).contains(x)
) -> (representative(f, c).apply(x) ~= x) {
    lift_unique(f, submodule.whole(m), c, f, witness(f), x, x, inside, refl(f.apply(x)))
}

## Taking a representative twice leaves it unchanged, without additive inverses.
pub fn idempotent[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], c: span.BasisOf[I, R, s, n, submodule.range(f)], x: m.V
) -> (representative(f, c).apply(representative(f, c).apply(x)) ~= representative(f, c).apply(x)) {
    fixes_span(f, c, representative(f, c).apply(x), representative_span(f, c, x))
}

## Every vector in the kernel has zero representative.
pub fn kills_kernel[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], c: span.BasisOf[I, R, s, n, submodule.range(f)],
    x: m.V, h: submodule.kernel(f).contains(x)
) -> (representative(f, c).apply(x) ~= m.add.unit) {
    lift_eq(f, submodule.whole(m), c, f, witness(f), witness(f), x, m.add.unit,
        h >> Id.reverse(f.laws.zero)) >> representative(f, c).laws.zero
}

## Subtracts an endomorphism from the identity. When the map is idempotent, so is its complement.
pub fn complement[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    h: linear_map.Map[R, s, m, m], g: monoid.Inverses[m.V, m.add]
) -> linear_map.Map[R, s, m, m] {
    # Building this as a composite of add and negate gives a false cycle with image coordinates on alpha.2.
    let delta = (x: m.V) => m.add.join(x, g.inv(h.apply(x)));
    let neg = linear_map.negate(m, g);
    linear_map.Map[R, s, m, m] {
        apply: delta,
        laws: linear_map.Laws[R, s, m, m, delta] {
            zero: m.add.left(g.inv(h.apply(m.add.unit))) >> Id.map(g.inv, h.laws.zero) >> neg.laws.zero,
            add: (x, y) => Id.map(t => m.add.join(m.add.join(x, y), t),
                Id.map(g.inv, h.laws.add(x, y)) >> neg.laws.add(h.apply(x), h.apply(y))) >>
                monoid.interchange(m.add, m.comm, x, y, g.inv(h.apply(x)), g.inv(h.apply(y))),
            scale: (a, x) => Id.map(t => m.add.join(m.scale(a, x), t),
                Id.map(g.inv, h.laws.scale(a, x)) >> neg.laws.scale(a, h.apply(x))) >>
                Id.reverse(m.scale_add(a, x, g.inv(h.apply(x))))
        }
    }
}

## The complement and the original map sum to the identity, even without idempotence.
pub fn decompose[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    h: linear_map.Map[R, s, m, m], g: monoid.Inverses[m.V, m.add], x: m.V
) -> (m.add.join(complement(h, g).apply(x), h.apply(x)) ~= x) {
    monoid.div_mul(g, x, h.apply(x))
}

## The complement fixes every vector sent to zero by the original map.
pub fn complement_fixes[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    h: linear_map.Map[R, s, m, m], g: monoid.Inverses[m.V, m.add], x: m.V, zero: h.apply(x) ~= m.add.unit
) -> (complement(h, g).apply(x) ~= x) {
    Id.map(t => m.add.join(x, t), Id.map(g.inv, zero) >> monoid.inverse_unit(g)) >> m.add.right(x)
}

## If applying `h` twice at `x` is the same as applying it once, the complementary component lies in its kernel.
pub fn complement_in_kernel[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    h: linear_map.Map[R, s, m, m], g: monoid.Inverses[m.V, m.add],
    x: m.V, fixed: h.apply(h.apply(x)) ~= h.apply(x)
) -> submodule.kernel(h).contains(complement(h, g).apply(x)) {
    monoid.map_div_eq_unit(linear_map.additive(h), g, x, h.apply(x), Id.reverse(fixed))
}

## Pointwise idempotence of `h` at `x` implies pointwise idempotence of the complement there.
pub fn complement_idempotent[R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s]](
    h: linear_map.Map[R, s, m, m], g: monoid.Inverses[m.V, m.add],
    x: m.V, fixed: h.apply(h.apply(x)) ~= h.apply(x)
) -> (complement(h, g).apply(complement(h, g).apply(x)) ~= complement(h, g).apply(x)) {
    complement_fixes(h, g, complement(h, g).apply(x), complement_in_kernel(h, g, x, fixed))
}

## Subtracts the representative to project onto the kernel. Only source vectors need additive inverses.
pub open fn kernel[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], c: span.BasisOf[I, R, s, n, submodule.range(f)], g: monoid.Inverses[m.V, m.add]
) -> linear_map.Map[R, s, m, m] {
    complement(representative(f, c), g)
}

## The difference from the selected representative lies in the kernel.
pub fn in_kernel[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], c: span.BasisOf[I, R, s, n, submodule.range(f)], g: monoid.Inverses[m.V, m.add], x: m.V
) -> submodule.kernel(f).contains(kernel(f, c, g).apply(x)) {
    monoid.map_div_eq_unit(linear_map.additive(f), g, x, representative(f, c).apply(x),
        Id.reverse(map_representative(f, c, x)))
}

## The kernel projection fixes every kernel vector. Together with `in_kernel` this gives idempotence.
pub fn kernel_fixes[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], c: span.BasisOf[I, R, s, n, submodule.range(f)],
    g: monoid.Inverses[m.V, m.add], x: m.V, h: submodule.kernel(f).contains(x)
) -> (kernel(f, c, g).apply(x) ~= x) {
    complement_fixes(representative(f, c), g, x, kills_kernel(f, c, x, h))
}

## A kernel vector and a vector in the span of the chosen preimages can sum to `x` in only one way.
pub fn decompose_unique[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], c: span.BasisOf[I, R, s, n, submodule.range(f)],
    g: monoid.Inverses[m.V, m.add], x: m.V, u: m.V, v: m.V, killed: submodule.kernel(f).contains(u),
    inside: span.generated(m, c.indices, preimages(f, submodule.whole(m), c)).contains(v), sum: m.add.join(u, v) ~= x
) -> finite.Pair[kernel(f, c, g).apply(x) ~= u, representative(f, c).apply(x) ~= v] {
    let same = Id.reverse(n.add.left(f.apply(v))) >> Id.map(t => n.add.join(t, f.apply(v)), Id.reverse(killed)) >>
        Id.reverse(f.laws.add(u, v)) >> Id.map(f.apply, sum);
    let right = lift_unique(f, submodule.whole(m), c, f, witness(f), x, v, inside, same);
    let left = monoid.cancel_right(g, v, kernel(f, c, g).apply(x), u,
        Id.map(t => m.add.join(kernel(f, c, g).apply(x), t), Id.reverse(right)) >>
            decompose(representative(f, c), g, x) >> Id.reverse(sum));
    finite.pair(left, right)
}

fn test_natural_lift() -> Bool {
    let s = semiring.naturals;
    let m = semimodule.regular(s);
    let p = submodule.whole(semimodule.plane(s));
    let f = linear_map.first(m, m);
    let b = span.whole_basis(coordinates.regular(s));
    let c = span.transfer(b, submodule.range(f),
        y => _ => submodule.hit(f, p, finite.pair(y, finite.one), ()), _ => _ => ());
    let pick = (y: Nat) => submodule.hit(f, p, finite.pair(y, finite.zero), ());
    let l = lift(f, p, c, linear_map.identity(m), pick);
    # The same pointwise witnesses give a different lift if the basis preimage changes.
    let other = span.transfer(b, submodule.range(f), y => _ => pick(y), _ => _ => ());
    let two = finite.next(finite.one);
    let x = l.apply(two);
    let y = lift(f, p, other, linear_map.identity(m), pick).apply(two);
    if (x.fst == two, x.snd == two, y.fst == two) { y.snd == finite.zero } else { false }
}

fn test_zero_map() -> Bool {
    let r = ring.integers;
    let m = semimodule.regular(r.base);
    let f = linear_map.zero(m, m);
    let c = span.transfer(span.zero_basis(m), submodule.range(f),
        y => h => submodule.Hit[Int, r.base, m, m, f, submodule.whole(m), y] {
            input: 0, inside: (), reaches: Id.reverse(h)
        }, _ => h => Id.reverse(h.reaches));
    let h = representative(f, c);
    let k = kernel(f, c, r.negatives);
    if h.apply(-7) == 0 { k.apply(-7) == -7 } else { false }
}
