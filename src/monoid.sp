@doc.module("Monoids, homomorphisms, and inverses. Commutativity is a separate assumption.")

infixr:30 ">>" = Id.compose;

## An associative operation on `A` with a two-sided identity. Factors need not commute.
pub type Monoid[A: Type@<0>] {
    ## The identity element, also the value of an empty product.
    pub field unit: A;
    ## Combines two elements in the given order.
    pub field join: (A, A) -> A;
    ## The identity on the left leaves the right operand unchanged.
    pub field left: (x: A) -> (join(unit, x) ~= x);
    ## The identity on the right leaves the left operand unchanged.
    pub field right: (x: A) -> (join(x, unit) ~= x);
    ## Reassociates three factors without changing their order.
    pub field assoc: (x: A, y: A, z: A) -> (join(join(x, y), z) ~= join(x, join(y, z)));
}

## The law that swapping any two operands of `m.join` preserves the result.
pub open fn Commutative[A: Type@<0>](m: Monoid[A]) -> Type {
    (x: A, y: A) -> (m.join(x, y) ~= m.join(y, x))
}

## Exchanges the middle factors `b` and `c` in a product of two pairs. Requires commutativity.
pub fn interchange[A: Type@<0>](
    m: Monoid[A], commute: Commutative(m), a: A, b: A, c: A, d: A
) -> (m.join(m.join(a, b), m.join(c, d)) ~= m.join(m.join(a, c), m.join(b, d))) {
    let inner = Id.reverse(m.assoc(b, c, d)) >>
        Id.map(x => m.join(x, d), commute(b, c)) >> m.assoc(c, b, d);
    m.assoc(a, b, m.join(c, d)) >> Id.map(x => m.join(a, x), inner) >>
        Id.reverse(m.assoc(a, c, m.join(b, d)))
}

## A map from monoid `m` to monoid `n` that preserves the identity and the operation.
pub type Hom[A: Type@<0>, B: Type@<0>, m: Monoid[A], n: Monoid[B]] {
    ## Maps a source element to the target monoid.
    pub field apply: A -> B;
    ## Maps the source identity to the target identity, so empty products are preserved.
    pub field unit: apply(m.unit) ~= n.unit;
    ## Mapping a product gives the product of the images in the same order.
    pub field join: (x: A, y: A) -> (apply(m.join(x, y)) ~= n.join(apply(x), apply(y)));
}

## The homomorphism that fixes every element of `m`.
pub open fn identity[A: Type@<0>](m: Monoid[A]) -> Hom[A, A, m, m] {
    Hom[A, A, m, m] {
        apply: x => x, unit: refl(m.unit), join: (x, y) => refl(m.join(x, y))
    }
}

## Composes homomorphisms by applying `f` first and `g` second.
pub open fn compose[
    A: Type@<0>, B: Type@<0>, C: Type@<0>, m: Monoid[A], n: Monoid[B], p: Monoid[C]
](g: Hom[B, C, n, p], f: Hom[A, B, m, n]) -> Hom[A, C, m, p] {
    Hom[A, C, m, p] {
        apply: x => g.apply(f.apply(x)),
        unit: Id.map(g.apply, f.unit) >> g.unit,
        join: (x, y) => Id.map(g.apply, f.join(x, y)) >> g.join(f.apply(x), f.apply(y))
    }
}

## Equips `m` with a left inverse for every element. `right_inverse` derives the other inverse law.
pub type Inverses[A: Type@<0>, m: Monoid[A]] {
    ## Returns the chosen inverse of an element.
    pub field inv: A -> A;
    ## Multiplying `x` on the left by `inv(x)` gives the identity.
    pub field left: (x: A) -> (m.join(inv(x), x) ~= m.unit);
}

fn undo[A: Type@<0>, m: Monoid[A]](g: Inverses[A, m], x: A, y: A) -> (
    m.join(g.inv(x), m.join(x, y)) ~= y
) {
    Id.reverse(m.assoc(g.inv(x), x, y)) >> Id.map(t => m.join(t, y), g.left(x)) >> m.left(y)
}

## Cancels the common left factor `x` using its inverse, without commuting any factors.
pub fn cancel_left[A: Type@<0>, m: Monoid[A]](
    g: Inverses[A, m], x: A, y: A, z: A, same: m.join(x, y) ~= m.join(x, z)
) -> (y ~= z) {
    Id.reverse(undo(g, x, y)) >> Id.map(t => m.join(g.inv(x), t), same) >> undo(g, x, z)
}

## Proves that the chosen left inverse is also a right inverse.
pub fn right_inverse[A: Type@<0>, m: Monoid[A]](g: Inverses[A, m], x: A) -> (m.join(x, g.inv(x)) ~= m.unit) {
    cancel_left(g, g.inv(x), m.join(x, g.inv(x)), m.unit, undo(g, x, g.inv(x)) >> Id.reverse(m.right(g.inv(x))))
}

## Cancels the common right factor `x` using the derived right inverse law.
pub fn cancel_right[A: Type@<0>, m: Monoid[A]](
    g: Inverses[A, m], x: A, y: A, z: A, same: m.join(y, x) ~= m.join(z, x)
) -> (y ~= z) {
    let remove = (a: A) => m.assoc(a, x, g.inv(x)) >>
        Id.map(t => m.join(a, t), right_inverse(g, x)) >> m.right(a);
    Id.reverse(remove(y)) >> Id.map(t => m.join(t, g.inv(x)), same) >> remove(z)
}

## Identifies any right inverse `y` of `x` with the chosen inverse of `x`.
pub fn inverse_unique[A: Type@<0>, m: Monoid[A]](
    g: Inverses[A, m], x: A, y: A, right: m.join(x, y) ~= m.unit
) -> (y ~= g.inv(x)) {
    cancel_left(g, x, y, g.inv(x), right >> Id.reverse(right_inverse(g, x)))
}

## The group identity is its own inverse.
pub fn inverse_unit[A: Type@<0>, m: Monoid[A]](g: Inverses[A, m]) -> (g.inv(m.unit) ~= m.unit) {
    Id.reverse(inverse_unique(g, m.unit, m.unit, m.left(m.unit)))
}

## Taking the inverse twice recovers the original element.
pub fn inverse_inverse[A: Type@<0>, m: Monoid[A]](g: Inverses[A, m], x: A) -> (g.inv(g.inv(x)) ~= x) {
    Id.reverse(inverse_unique(g, g.inv(x), x, g.left(x)))
}

## Inverts a product by reversing the order of the two inverses.
pub fn inverse_product[A: Type@<0>, m: Monoid[A]](g: Inverses[A, m], x: A, y: A) -> (
    g.inv(m.join(x, y)) ~= m.join(g.inv(y), g.inv(x))
) {
    let reduce = Id.reverse(m.assoc(y, g.inv(y), g.inv(x))) >>
        Id.map(t => m.join(t, g.inv(x)), right_inverse(g, y)) >> m.left(g.inv(x));
    let right = m.assoc(x, y, m.join(g.inv(y), g.inv(x))) >>
        Id.map(t => m.join(x, t), reduce) >> right_inverse(g, x);
    Id.reverse(inverse_unique(g, m.join(x, y), m.join(g.inv(y), g.inv(x)), right))
}

## If every element squares to the identity, each is its own inverse and the monoid is commutative.
pub fn comm_of_square[A: Type@<0>](
    m: Monoid[A], square: (x: A) -> (m.join(x, x) ~= m.unit)
) -> Commutative(m) {
    let g = Inverses[A, m] { inv: x => x, left: square };
    (x, y) => inverse_product(g, x, y)
}

## Conjugation by `x` sends `y` to `x * y * x⁻¹` and preserves ordered products.
pub open fn conjugate[A: Type@<0>, m: Monoid[A]](g: Inverses[A, m], x: A) -> Hom[A, A, m, m] {
    let a = g.inv(x);
    Hom[A, A, m, m] {
        apply: y => m.join(m.join(x, y), a),
        unit: Id.map(t => m.join(t, a), m.right(x)) >> right_inverse(g, x),
        join: (y, z) => {
            let xy = m.join(x, y);
            let cancel = m.assoc(xy, a, m.join(x, z)) >>
                Id.map(t => m.join(xy, t), undo(g, x, z)) >> m.assoc(x, y, z);
            Id.map(t => m.join(t, a), Id.reverse(cancel)) >> m.assoc(m.join(xy, a), m.join(x, z), a)
        }
    }
}

## The commutator `x * y * x⁻¹ * y⁻¹`, with the order of the inverses fixed as shown.
pub fn commutator[A: Type@<0>, m: Monoid[A]](g: Inverses[A, m], x: A, y: A) -> A {
    m.join(conjugate(g, x).apply(y), g.inv(y))
}

## Multiplying `x * y⁻¹` on the right by `y` recovers `x`, without commuting the factors.
pub fn div_mul[A: Type@<0>, m: Monoid[A]](g: Inverses[A, m], x: A, y: A) -> (
    m.join(m.join(x, g.inv(y)), y) ~= x
) {
    m.assoc(x, g.inv(y), y) >> Id.map(t => m.join(x, t), g.left(y)) >> m.right(x)
}

## Equal images imply that `x * y⁻¹` maps to the identity. Only the source needs inverses.
pub fn map_div_eq_unit[A: Type@<0>, B: Type@<0>, m: Monoid[A], n: Monoid[B]](
    h: Hom[A, B, m, n], g: Inverses[A, m], x: A, y: A, same: h.apply(x) ~= h.apply(y)
) -> (h.apply(m.join(x, g.inv(y))) ~= n.unit) {
    h.join(x, g.inv(y)) >> Id.map(t => n.join(t, h.apply(g.inv(y))), same) >>
        Id.reverse(h.join(y, g.inv(y))) >> Id.map(h.apply, right_inverse(g, y)) >> h.unit
}

## The image of a commutator is the identity if the two images commute.
## The target need not be a group or globally commutative.
pub fn map_commutator[A: Type@<0>, B: Type@<0>, m: Monoid[A], n: Monoid[B]](
    h: Hom[A, B, m, n], g: Inverses[A, m], x: A, y: A,
    swap: n.join(h.apply(x), h.apply(y)) ~= n.join(h.apply(y), h.apply(x))
) -> (h.apply(commutator(g, x, y)) ~= n.unit) {
    let flip = h.join(x, y) >> swap >> Id.reverse(h.join(y, x));
    let cancel = m.assoc(y, x, g.inv(x)) >> Id.map(t => m.join(y, t), right_inverse(g, x)) >> m.right(y);
    let fix = h.join(m.join(x, y), g.inv(x)) >> Id.map(t => n.join(t, h.apply(g.inv(x))), flip) >>
        Id.reverse(h.join(m.join(y, x), g.inv(x))) >> Id.map(h.apply, cancel);
    map_div_eq_unit(h, g, conjugate(g, x).apply(y), y, fix)
}

## A homomorphism out of a group is injective if only the identity maps to the identity.
## The target may be any monoid: cancellation takes place in the source.
pub fn injective_of_kernel[A: Type@<0>, B: Type@<0>, m: Monoid[A], n: Monoid[B]](
    h: Hom[A, B, m, n], g: Inverses[A, m], trivial: (a: A, killed: h.apply(a) ~= n.unit) -> (a ~= m.unit),
    x: A, y: A, same: h.apply(x) ~= h.apply(y)
) -> (x ~= y) {
    let a = g.inv(y);
    let killed = map_div_eq_unit(h, g, x, y, same);
    cancel_right(g, a, x, y, trivial(m.join(x, a), killed) >> Id.reverse(right_inverse(g, y)))
}

## A monoid homomorphism between groups preserves inverses without an additional axiom.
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

## The monoid of lists under concatenation, with `[]` as identity. Order matters in general.
pub open fn lists[A: Type@<0>]() -> Monoid[List[A]] {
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
