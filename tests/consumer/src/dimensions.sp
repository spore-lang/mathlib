import coordinates;
import dimension;
import dual_number;
import elimination;
import equality;
import fields;
import finite;
import fold;
import linear_map;
import matmul;
import measure;
import nilpotent;
import power;
import ring;
import semimodule;

fn binary_size[I: Type@<0>](
    b: coordinates.Basis[I, Bool, fields.bits.scalars.base, semimodule.plane(fields.bits.scalars.base)]
) -> (finite.size(b.dual.indices.rows) ~= finite.next(finite.one)) {
    let f = fields.bits;
    let s = f.scalars.base;
    dimension.basis_size_eq(f.scalars, f.comm, f.distinct, semimodule.plane(s), b, coordinates.plane(s))
}

static scalars = dual_number.over(fields.bits.scalars);
static plane = semimodule.plane(scalars.base);
static axes = coordinates.plane(scalars.base).dual;

# A generating list in this plane needs at least two positions. The coefficient
# ring has zero divisors, and the list need not be a basis or even duplicate-free.
fn generator_bound[J: Type@<0>](
    ys: List[J], v: J -> plane.V, c: (Bool, J) -> finite.Pair[Bool, Bool],
    span: (i: Bool) -> (semimodule.combine(plane, ys, j => c(i, j), v) ~= axes.vector(i))
) -> measure.at_most(finite.next(finite.one), finite.size(ys)) {
    let f = fields.bits;
    let constant = (x: finite.Pair[Bool, Bool]) => x.fst;
    dimension.dual_le_generators(scalars, dual_number.comm(f.scalars.base, f.comm),
        h => f.distinct(Id.map(constant, h)), plane, axes, ys, v, c, span)
}

fn split_bound[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    f: fields.Field[R], m: semimodule.Left[R, f.scalars.base], n: semimodule.Left[R, f.scalars.base],
    b: coordinates.Basis[I, R, f.scalars.base, m], c: coordinates.Basis[J, R, f.scalars.base, n],
    embed: linear_map.Map[R, f.scalars.base, m, n], project: linear_map.Map[R, f.scalars.base, n, m],
    left: (x: m.V) -> (project.apply(embed.apply(x)) ~= x)
) -> measure.at_most(finite.size(b.dual.indices.rows), finite.size(c.dual.indices.rows)) {
    let d = coordinates.map_dual(b.dual, embed, project, left);
    dimension.dual_le_basis(f.scalars, f.comm, f.distinct, n, d, c)
}

fn clear_column(a: (Bool, Bool) -> Int, b: (Bool, Unit) -> Int) -> (
    matmul.mul(ring.integers.base, [true], elimination.clear(ring.integers, a, false, false), b)(true, ()) ~=
        a(false, false) * matmul.mul(ring.integers.base, finite.bits.rows, a, b)(true, ()) +
        Int.negate(a(true, false)) * matmul.mul(ring.integers.base, finite.bits.rows, a, b)(false, ())
) {
    elimination.clear_mul(ring.integers, a, b, false, finite.here(false, [true]), true, (),
        ring.int_comm(a(false, false), a(true, false)))
}

pub fn test_binary_pivot() -> Bool {
    let r = fields.bits.scalars;
    let a = (i: Bool, j: Bool) => if i { if j { false } else { true } } else { true };
    let c = elimination.clear(r, a, false, false);
    if c(true, false) { false } else { c(true, true) }
}

pub fn test_zero_divisor() -> Bool {
    let s = ring.integers.base;
    let t = dual_number.scalars(s);
    let x = dual_number.epsilon(s);
    let square = nilpotent.of_square_zero(t, x, dual_number.square_zero(s));
    let y = finite.pair(3, 7);
    let z = t.mul.join(x, y);
    let comm = dual_number.comm(s, ring.int_comm);
    let w = nilpotent.mul(square, y, comm(x, y));
    let xs = [(), ()];
    let proof = nilpotent.sum(t, comm, xs, _ => z, (_, _) => w);
    let twice = fold.product(t.add, xs, _ => z);
    let p = power.pow(t.mul, twice, proof.exponent);
    if (twice.fst == 0, twice.snd == 6) {
        equality.product(equality.integers, equality.integers).same(p, t.add.unit)
    } else { false }
}

fn plane_rows[I: Type@<0>](
    d: equality.Decidable[I], xs: finite.Enumeration[I], a: (I, Bool) -> finite.Pair[Bool, Bool],
    independent: matmul.TrivialLeftKernel(scalars.base, xs, a)
) -> measure.at_most(finite.size(xs.rows), finite.next(finite.one)) {
    let f = fields.bits;
    let constant = (x: finite.Pair[Bool, Bool]) => x.fst;
    dimension.row_bound(scalars, dual_number.comm(f.scalars.base, f.comm),
        h => f.distinct(Id.map(constant, h)), d, xs, equality.bits, finite.bits, a, independent)
}

static epsilon = dual_number.epsilon(fields.bits.scalars.base);
static singleton = (_: Unit, _: Unit) => epsilon;

# A nonzero row need not be independent: multiplying this one by ε gives zero.
fn epsilon_kernel(trivial: matmul.TrivialLeftKernel(scalars.base, finite.unit, singleton)) -> Empty {
    let linear = (x: finite.Pair[Bool, Bool]) => x.snd;
    fields.bits.distinct(Id.map(linear, trivial(_ => epsilon, _ => refl(scalars.base.add.unit), ())))
}

pub fn test_annihilated() -> Bool {
    let y = matmul.row_mul(scalars.base, finite.unit.rows, _ => epsilon, singleton)(());
    if epsilon.snd { equality.product(equality.bits, equality.bits).same(y, scalars.base.add.unit) } else { false }
}
