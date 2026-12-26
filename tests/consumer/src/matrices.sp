import coordinates;
import equality;
import fields;
import finite;
import integer;
import linear_map;
import matmul;
import monoid;
import operators;
import representation;
import ring;
import semimodule;
import semiring;
import vector;

infixr:30 ">>" = Id.compose;

fn plane_size[I: Type@<0>](b: coordinates.Basis[I, Int, ring.integers.base, semimodule.plane(ring.integers.base)]) -> (
    finite.size(b.dual.indices.rows) ~= finite.next(finite.one)
) {
    representation.size_eq(ring.int_comm, ring.nat_cast_injective, b, coordinates.plane(ring.integers.base))
}

fn by_first(v: finite.Pair[Int, Int]) -> (
    linear_map.Map[Int, ring.integers.base, semimodule.plane(ring.integers.base), semimodule.plane(ring.integers.base)]
) {
    let s = ring.integers.base;
    let m = semimodule.regular(s);
    linear_map.compose(linear_map.extend(semimodule.plane(s), v), linear_map.first(m, m))
}

fn trace_first[I: Type@<0>](
    b: coordinates.Basis[I, Int, ring.integers.base, semimodule.plane(ring.integers.base)], v: finite.Pair[Int, Int]
) -> (representation.trace(b, by_first(v)) ~= v.fst) {
    let m = semimodule.regular(ring.integers.base);
    representation.trace_rank_one(ring.int_comm, b, v, linear_map.first(m, m))
}

fn parity_dot[I: Type@<0>](xs: List[I], x: I -> Int, y: I -> Int) -> (
    integer.odd(vector.dot(xs, x, y)) ~=
        matmul.row_mul(fields.bits.scalars.base, xs, i => integer.odd(x(i)),
            (i: I, _: Unit) => integer.odd(y(i)))(())
) {
    matmul.map_mul(fields.parity, xs, (_: Unit, i: I) => x(i), (i: I, _: Unit) => y(i), (), ())
}

fn cancel_shears[R: Type@<0>](
    s: semiring.Semiring[R], a: R, b: R, cancel: s.add.join(a, b) ~= s.add.unit, v: finite.Pair[R, R]
) -> (operators.shear(s, b).apply(operators.shear(s, a).apply(v)) ~= v) {
    let wa = s.mul.join(v.snd, a);
    let wb = s.mul.join(v.snd, b);
    let first = s.add.assoc(v.fst, wa, wb) >>
        Id.map(t => s.add.join(v.fst, t), Id.reverse(s.mul_add(v.snd, a, b)) >>
            Id.map(t => s.mul.join(v.snd, t), cancel) >> s.mul_zero(v.snd)) >> s.add.right(v.fst);
    finite.pair_equal(operators.shear(s, b).apply(operators.shear(s, a).apply(v)), v, first, refl(v.snd))
}

fn tilted[R: Type@<0>](r: ring.Ring[R], a: R) -> coordinates.Basis[Bool, R, r.base, semimodule.plane(r.base)] {
    let s = r.base;
    let b = r.negatives.inv(a);
    coordinates.map_basis(coordinates.plane(s), operators.shear(s, a), operators.shear(s, b),
        v => cancel_shears(s, a, b, monoid.right_inverse(r.negatives, a), v),
        v => cancel_shears(s, b, a, r.negatives.left(a), v))
}

pub fn test_composition_order() -> Bool {
    let s = ring.integers.base;
    let m = semimodule.regular(s);
    let d = coordinates.regular(s).dual;
    let e = coordinates.plane(s).dual;
    let f = linear_map.extend(semimodule.plane(s), finite.pair(2, -3));
    let g = linear_map.first(m, m);
    let a = representation.matrix(d, e, f);
    let b = representation.matrix(e, d, g);
    let small = matmul.mul(s, e.indices.rows, a, b);
    let large = matmul.mul(s, d.indices.rows, b, a);
    let composite = representation.matrix(e, e, linear_map.compose(f, g));
    if (small((), ()) == 2, large(false, true) == -3, composite(false, true) == -3) {
        composite(true, false) == 0
    } else { false }
}

pub fn test_basis_change() -> Bool {
    let s = ring.integers.base;
    let d = coordinates.plane(s).dual;
    let e = tilted(ring.integers, 3).dual;
    let to = representation.change(d, e);
    let back = representation.change(e, d);
    let row = (i: Bool) => if i { -3 } else { 2 };
    let u = matmul.row_mul(s, d.indices.rows, row, to);
    let v = matmul.row_mul(s, e.indices.rows, u, back);
    if (u(false) == 11, u(true) == -3, v(false) == 2) { v(true) == -3 } else { false }
}

pub fn test_trace() -> Bool {
    let b = coordinates.plane(ring.integers.base);
    let c = tilted(ring.integers, 3);
    let f = by_first(finite.pair(2, 1));
    let a = representation.matrix(c.dual, c.dual, f);
    if (a(false, false) == -1, a(true, true) == 3, representation.trace(b, f) == 2) {
        representation.trace(c, f) == 2
    } else { false }
}

pub fn test_characteristic_two() -> Bool {
    let s = fields.bits.scalars.base;
    let b = coordinates.plane(s);
    let two = finite.size(b.dual.indices.rows);
    if (Int.of_nat(two) == 2, b.dual.coord(false).apply(b.dual.vector(false))) {
        if representation.trace(b, linear_map.identity(semimodule.plane(s))) { false } else {
            equality.bits.same(semiring.cast(s).apply(two), false)
        }
    } else { false }
}

fn identity_square[I: Type@<0>](
    xs: finite.Enumeration[I], d: equality.Decidable[I], i: I, j: I
) -> (value: Nat, : value ~= matmul.identity(semiring.naturals, d)(i, j)) {
    let s = semiring.naturals;
    let id = matmul.identity(s, d);
    (matmul.mul(s, xs.rows, id, id)(i, j), matmul.identity_mul(s, d, xs, id, i, j))
}

pub fn test_cube_trace() -> Bool {
    let cube = finite.product(finite.product(finite.bits, finite.bits), finite.bits);
    let equal = equality.product(equality.product(equality.bits, equality.bits), equality.bits);
    let result = matmul.trace(semiring.naturals, cube.rows, (i, j) => {
        let (let value, _) = identity_square(cube, equal, i, j);
        value
    });
    Int.of_nat(result) == 8
}
