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
pub fn identity[A: Type@<0>](m: Monoid[A]) -> Hom[A, A, m, m] {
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

## Taking the inverse twice recovers the original element.
pub fn inverse_inverse[A: Type@<0>, m: Monoid[A]](g: Inverses[A, m], x: A) -> (g.inv(g.inv(x)) ~= x) {
    Id.reverse(inverse_unique(g, g.inv(x), x, g.left(x)))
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
