import coordinates;
import dimension;
import direct_sum;
import equality;
import fields;
import finite;
import fold;
import grassmann;
import halving;
import integer;
import linear_map;
import matmul;
import measure;
import monoid;
import projection;
import rank_nullity;
import reindex;
import ring;
import semimodule;
import semiring;
import span;
import submodule;

infixr:30 ">>" = Id.compose;

fn vectors[R: Type@<0>](s: semiring.Semiring[R]) -> Bool -> finite.Pair[R, R] {
    (i: Bool) => finite.pair(if i { s.add.unit } else { s.mul.unit }, s.mul.unit)
}

fn evaluate[R: Type@<0>](s: semiring.Semiring[R], c: Bool -> R) -> (
    semimodule.combine(semimodule.plane(s), finite.bits.rows, c, vectors(s)) ~=
        finite.pair(c(false), s.add.join(c(false), c(true)))
) {
    let x = c(false);
    let y = c(true);
    let add = s.add;
    let mul = s.mul;
    let left = Id.map(t => add.join(mul.join(x, mul.unit), t),
        add.right(mul.join(y, add.unit)) >> s.mul_zero(y)) >>
        add.right(mul.join(x, mul.unit)) >> mul.right(x);
    let right = Id.map(t => add.join(mul.join(x, mul.unit), t),
        add.right(mul.join(y, mul.unit)) >> mul.right(y)) >> Id.map(t => add.join(t, y), mul.right(x));
    finite.pair_equal(semimodule.combine(semimodule.plane(s), finite.bits.rows, c, vectors(s)),
        finite.pair(x, add.join(x, y)), left, right)
}

fn trivial[R: Type@<0>](s: semiring.Semiring[R], c: Bool -> R,
    zero: semimodule.combine(semimodule.plane(s), finite.bits.rows, c, vectors(s)) ~= semimodule.plane(s).add.unit, i: Bool
) -> (c(i) ~= s.add.unit) {
    let same = Id.reverse(evaluate(s, c)) >> zero;
    let first = Id.map((p: finite.Pair[R, R]) => p.fst, same);
    match i {
        Bool.False {} => first,
        Bool.True {} => Id.reverse(s.add.left(c(true))) >>
            Id.map(t => s.add.join(t, c(true)), Id.reverse(first)) >> Id.map((p: finite.Pair[R, R]) => p.snd, same)
    }
}

fn solve[R: Type@<0>](r: ring.Ring[R]) -> span.Spans(semimodule.plane(r.base), finite.bits, vectors(r.base)) {
    let s = r.base;
    let a = s.add;
    (p: finite.Pair[R, R]) => {
        let x = p.fst;
        let y = p.snd;
        let c = (i: Bool) => if i { a.join(r.negatives.inv(x), y) } else { x };
        let recover = Id.reverse(a.assoc(x, r.negatives.inv(x), y)) >>
            Id.map(t => a.join(t, y), monoid.right_inverse(r.negatives, x)) >> a.left(y);
        span.Expression[Bool, R, s, semimodule.plane(s), finite.bits, vectors(s), p] {
            coeff: c,
            expands: evaluate(s, c) >> Id.map(t => finite.pair(x, t), recover)
        }
    }
}

fn diagonal[R: Type@<0>](r: ring.Ring[R]) -> coordinates.Basis[Bool, R, r.base, semimodule.plane(r.base)] {
    let s = r.base;
    let m = semimodule.plane(s);
    let unique = span.independent_of_zero(r, m, finite.bits, vectors(s), (c, h, i) => trivial(s, c, h, i));
    span.basis(m, finite.bits, equality.bits, vectors(s), solve(r), unique)
}

fn other_label[R: Type@<0>, s: semiring.Semiring[R]](m: semimodule.Left[R, s], x: m.V) -> (
    span.generator(m, finite.either(finite.unit, finite.unit), equality.either(equality.unit, equality.unit),
        _ => x, finite.left[Unit, Unit](())).coeff(finite.right[Unit, Unit](())) ~= s.add.unit
) {
    refl(s.add.unit)
}

fn scaled_sum_coefficient[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s],
    xs: finite.Enumeration[I], v: I -> m.V, x: m.V, y: m.V
](
    a: R, h: span.Expression[I, R, s, m, xs, v, x], k: span.Expression[I, R, s, m, xs, v, y], i: I
) -> (
    span.generated(m, xs, v).add(m.scale(a, x), y, span.generated(m, xs, v).scale(a, x, h), k).coeff(i) ~=
        s.add.join(s.mul.join(a, h.coeff(i)), k.coeff(i))
) {
    refl(s.add.join(s.mul.join(a, h.coeff(i)), k.coeff(i)))
}

fn scale_coefficient[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], xs: finite.Enumeration[I], v: I -> n.V,
    e: (x: m.V) -> span.Expression[I, R, s, n, xs, v, f.apply(x)], unique: span.Independent(n, xs, v),
    i: I, a: R, x: m.V
) -> (e(m.scale(a, x)).coeff(i) ~= s.mul.join(a, e(x).coeff(i))) {
    span.pull_coord(f, xs, v, e, unique, i).laws.scale(a, x)
}

fn check_coordinates(
    b: coordinates.Basis[Bool, Int, ring.integers.base, semimodule.plane(ring.integers.base)]
) -> Bool {
    let p = finite.pair(-3, 5);
    let x = b.dual.coord(false).apply(p);
    let y = b.dual.coord(true).apply(p);
    let check: finite.Pair[Int, Int] = coordinates.synthesize(b.dual, i => if i { y } else { x });
    if (x == -3, y == 8) { equality.product(equality.integers, equality.integers).same(check, p) } else { false }
}

pub fn test_diagonal() -> Bool {
    check_coordinates(diagonal(ring.integers))
}

static naturals = semimodule.regular(semiring.naturals);
static ones = (_: Bool) => finite.one;

# Over the naturals the pair (1, 1) has no nonzero relation to zero.
fn trivial_naturals(c: Bool -> Nat, zero: semimodule.combine(naturals, finite.bits.rows, c, ones) ~= finite.zero, i: Bool) -> (
    c(i) ~= finite.zero
) {
    let xs = finite.bits;
    let d = equality.bits;
    let p = (j: Bool) => d.same(j, i);
    let once = xs.once(i, p, d.diagonal(i), j => d.reflects(j, i));
    let bound = measure.term_bound(xs.rows, c, i, p, once, j => d.reflects(j, i));
    let total = Id.reverse(zero) >>
        fold.congr(measure.addition, xs.rows, j => c(j) * finite.one, c, j => semiring.naturals.mul.right(c(j))) >>
        reindex.fold_sum(xs.rows, c);
    measure.below_zero(c(i), Id.map(t => c(i) <= t, total) >> bound)
}

# Nevertheless (1, 0) and (0, 1) both express one.
fn not_independent(unique: span.Independent(naturals, finite.bits, ones)) -> Empty {
    let a = (i: Bool) => if i { finite.one } else { finite.zero };
    let b = (i: Bool) => if i { finite.zero } else { finite.one };
    fields.bits.distinct(Id.map(measure.is_zero, unique(a, b, refl(finite.one), false)))
}

pub fn test_two_expressions() -> Bool {
    let a = span.generator(naturals, finite.bits, equality.bits, ones, false);
    let b = span.generator(naturals, finite.bits, equality.bits, ones, true);
    let eval = (c: Bool -> Nat) => semimodule.combine(naturals, finite.bits.rows, c, ones);
    if a.coeff(false) == b.coeff(false) { false } else { eval(a.coeff) == eval(b.coeff) }
}

static integers = semimodule.regular(ring.integers.base);

static id_map = linear_map.identity(integers);
static twice = linear_map.add(id_map, id_map);

# Multiplication by two is injective, but no integer-linear reader can send two to one.
fn injective(x: Int, y: Int, eq: twice.apply(x) ~= twice.apply(y)) -> (x ~= y) {
    submodule.injective_of_kernel(twice, ring.integers.negatives,
        z => h => halving.unshift(z, halving.double(z) >> h), x, y, eq)
}

fn independent_two() -> span.Independent(integers, finite.unit, _ => 2) {
    let d = coordinates.regular(ring.integers.base).dual;
    span.map_independent(twice, injective, finite.unit, d.vector, span.of_dual(d))
}

fn no_reader(f: linear_map.Map[Int, ring.integers.base, integers, integers], reads: f.apply(2) ~= 1) -> Empty {
    let even = Id.map(integer.odd, Id.reverse(reads) >> f.laws.add(1, 1)) >> integer.double(f.apply(1));
    fields.bits.distinct(Id.reverse(integer.odd_bit(true)) >> even)
}

fn graph_zero[I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], n: semimodule.Left[R, s], d: coordinates.Dual[I, R, s, m], w: I -> n.V, c: I -> R,
    zero: semimodule.combine(semimodule.product(m, n), d.indices.rows, c, i => finite.pair(d.vector(i), w(i))) ~=
        semimodule.product(m, n).add.unit, j: I
) -> (c(j) ~= s.add.unit) {
    let v = (i: I) => finite.pair(d.vector(i), w(i));
    let independent = span.independent_of_map(linear_map.first(m, n), d.indices, v, span.of_dual(d));
    span.coeff_zero(semimodule.product(m, n), d.indices, v, independent, c, zero, j)
}

fn projection_bound[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    f: fields.Field[R], b: coordinates.Basis[I, R, f.scalars.base, semimodule.plane(f.scalars.base)],
    c: coordinates.Basis[J, R, f.scalars.base, semimodule.regular(f.scalars.base)]
) -> measure.at_most(finite.size(c.dual.indices.rows), finite.size(b.dual.indices.rows)) {
    let s = f.scalars.base;
    let m = semimodule.regular(s);
    let plane = semimodule.plane(s);
    let project = linear_map.first(m, m);
    dimension.surjective_bound(f.scalars, f.comm, f.distinct, plane, m, project,
        y => submodule.hit(project, submodule.whole(plane), finite.pair(y, s.mul.unit), ()), b, c)
}

fn empty_span[R: Type@<0>, s: semiring.Semiring[R]](
    m: semimodule.Left[R, s], v: Empty -> m.V
) -> submodule.Included(span.generated(m, finite.empty, v), submodule.zero(m)) {
    span.le(finite.empty, v, submodule.zero(m), i => match i {})
}

# Both projections agree on the diagonal, even for a redundant family.
fn on_diagonal[I: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], xs: finite.Enumeration[I], v: I -> R, p: finite.Pair[R, R],
    h: span.Expression[I, R, s, semimodule.plane(s), xs, i => finite.pair(v(i), v(i)), p]
) -> (p.fst ~= p.snd) {
    let m = semimodule.regular(s);
    span.ext(linear_map.first(m, m), linear_map.second(m, m), h, i => refl(v(i)))
}

# Only the diagonal lies in the range. There is no preimage of (1, 0).
fn diagonal_bound[I: Type@<0>, R: Type@<0>](
    f: fields.Field[R], xs: finite.Enumeration[I], v: I -> R,
    spans: span.Spans(semimodule.regular(f.scalars.base), xs, v)
) -> measure.at_most(finite.one, finite.size(xs.rows)) {
    let s = f.scalars.base;
    let m = semimodule.regular(s);
    let id = linear_map.identity(m);
    let embed = linear_map.pair(id, id);
    let d = coordinates.map_dual(coordinates.regular(s).dual, embed, linear_map.first(m, m), x => refl(x));
    dimension.dual_le_range_generators(f.scalars, f.comm, f.distinct, m, semimodule.plane(s), embed,
        d, _ => submodule.hit(embed, submodule.whole(m), s.mul.unit, ()), xs, v, spans)
}

# The second coordinate is ignored by projection. Choosing it to be one is not a linear section.
pub fn test_projection() -> Bool {
    let s = ring.integers.base;
    let b = coordinates.plane(s);
    let f = linear_map.first(integers, integers);
    let p = submodule.whole(semimodule.plane(s));
    let projected = span.map_spans(f, y => submodule.hit(f, p, finite.pair(y, 1), ()),
        finite.bits, b.dual.vector, span.of_basis(b));
    let h = span.surjective_of_spans(f, finite.bits, b.dual.vector, projected, -7);
    let x: finite.Pair[Int, Int] = h.input;
    if x.fst == -7 { x.snd == 1 } else { false }
}

fn doubling_bound[I: Type@<0>, J: Type@<0>](
    b: coordinates.Basis[I, Int, ring.integers.base, integers], c: coordinates.Basis[J, Int, ring.integers.base, integers]
) -> measure.at_most(finite.size(b.dual.indices.rows), finite.size(c.dual.indices.rows)) {
    dimension.injective_bound(ring.integers, ring.int_comm, integer.one_ne_zero, integers, integers, twice, injective, b, c)
}

fn even_range[J: Type@<0>](
    ys: finite.Enumeration[J], v: J -> Int, spans: span.Spans(integers, ys, v)
) -> measure.at_most(finite.one, finite.size(ys.rows)) {
    dimension.independent_le_range_generators(ring.integers, ring.int_comm, integer.one_ne_zero, integers, integers, twice,
        equality.unit, finite.unit, _ => 2, independent_two(),
        _ => submodule.hit(twice, submodule.whole(integers), 1, ()), ys, v, spans)
}

fn doubled[I: Type@<0>](d: equality.Decidable[I]) -> (I, I) -> Int {
    let s = ring.integers.base;
    let id = matmul.identity(s, d);
    matmul.add(s, id, id)
}

fn doubled_kernel[I: Type@<0>](d: equality.Decidable[I], xs: finite.Enumeration[I]) -> (
    matmul.TrivialLeftKernel(ring.integers.base, xs, doubled(d))
) {
    let s = ring.integers.base;
    let id = matmul.identity(s, d);
    (c, zero, i) => {
        let row = (_: Unit, j: I) => c(j);
        let once = matmul.mul_identity(s, d, xs, row, (), i);
        let eq = matmul.mul_add(s, xs.rows, row, id, id, (), i) >> Id.map(t => t + t, once);
        halving.unshift(c(i), halving.double(c(i)) >> Id.reverse(eq) >> zero(i))
    }
}

# Even though 2 is not a unit, no factorization of 2I uses fewer positions than rows.
fn doubled_bound[I: Type@<0>, J: Type@<0>](
    d: equality.Decidable[I], xs: finite.Enumeration[I], ys: List[J], a: (I, J) -> Int, b: (J, I) -> Int,
    same: (i: I, j: I) -> (matmul.mul(ring.integers.base, ys, a, b)(i, j) ~= doubled(d)(i, j))
) -> measure.at_most(finite.size(xs.rows), finite.size(ys)) {
    dimension.row_factor_bound(ring.integers, ring.int_comm, integer.one_ne_zero, d, xs, ys, a, b, doubled(d), same, doubled_kernel(d, xs))
}

pub fn test_doubled() -> Bool {
    let c = (i: Bool) => if i { 5 } else { -3 };
    let y = matmul.row_mul(ring.integers.base, finite.bits.rows, c, doubled(equality.bits));
    if y(false) == -6 { y(true) == 10 } else { false }
}

static plane = semimodule.plane(ring.integers.base);
static read_first = linear_map.compose(twice, linear_map.first(integers, integers));

fn vertical() -> span.BasisOf[Unit, Int, ring.integers.base, plane, submodule.kernel(read_first)] {
    let s = ring.integers.base;
    let axis = linear_map.pair(linear_map.zero(integers, integers), id_map);
    let inj = (x: Int, y: Int, h: axis.apply(x) ~= axis.apply(y)) => Id.map(z => z.snd, h);
    let b = span.image_basis(axis, inj, span.whole_basis(coordinates.regular(s)));
    let le = submodule.range_le_kernel(axis, read_first, _ => refl(0));
    span.transfer(b, submodule.kernel(read_first), le, x => h =>
        submodule.Hit[Int, s, integers, plane, axis, submodule.whole(integers), x] {
            input: x.snd, inside: (),
            reaches: finite.pair_equal(axis.apply(x.snd), x, Id.reverse(injective(x.fst, 0, h)), refl(x.snd))
    })
}

# The even integers have a basis (2), but its coordinate reader cannot extend to all integers.
fn evens_with(height: Int) -> span.BasisOf[Unit, Int, ring.integers.base, integers, submodule.range(read_first)] {
    let s = ring.integers.base;
    let b = span.image_basis(twice, injective, span.whole_basis(coordinates.regular(s)));
    span.transfer(b, submodule.range(read_first), y => h =>
        submodule.Hit[Int, s, plane, integers, read_first, submodule.whole(plane), y] {
            input: finite.pair(h.input, height), inside: (), reaches: h.reaches
        }, y => h =>
            submodule.Hit[Int, s, integers, integers, twice, submodule.whole(integers), y] {
                input: h.input.fst, inside: (), reaches: h.reaches
    })
}

fn evens() -> span.BasisOf[Unit, Int, ring.integers.base, integers, submodule.range(read_first)] {
    evens_with(3)
}

fn basis_vectors[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base],
    f: linear_map.Map[R, r.base, m, n],
    b: span.BasisOf[I, R, r.base, m, submodule.kernel(f)], c: span.BasisOf[J, R, r.base, n, submodule.range(f)],
    k: Either[I, J]
) -> (
    rank_nullity.basis(r, m, n, f, b, c).dual.vector(k) ~= finite.concat[I, J, m.V](b.vector, j => c.member(j).input)(k)
) {
    refl(finite.concat[I, J, m.V](b.vector, j => c.member(j).input)(k))
}

fn check_lift(b: coordinates.Basis[Either[Unit, Unit], Int, ring.integers.base, plane]) -> Bool {
    let left = finite.left[Unit, Unit](());
    let right = finite.right[Unit, Unit](());
    let d = b.dual;
    let v = finite.pair(-2, 5);
    let l = d.coord(left).apply(v);
    let r = d.coord(right).apply(v);
    let rebuilt = coordinates.synthesize(d, finite.concat[Unit, Unit, Int](_ => l, _ => r));
    if (l == 11, r == -2, rebuilt.fst == -2) { rebuilt.snd == 5 } else { false }
}

pub fn test_lifted_basis() -> Bool {
    check_lift(rank_nullity.basis(ring.integers, plane, integers, read_first, vertical(), evens()))
}

fn plane_dimension[I: Type@<0>](
    b: coordinates.Basis[I, Int, ring.integers.base, plane]
) -> (finite.next(finite.one) ~= finite.size(b.dual.indices.rows)) {
    rank_nullity.formula(ring.integers, ring.int_comm, integer.one_ne_zero, plane, integers, read_first, vertical(), evens(), b)
}

fn trivial_kernel(p: submodule.Submodule[Int, ring.integers.base, integers]) -> span.BasisOf[
    Empty, Int, ring.integers.base, integers, submodule.inter(p, submodule.kernel(twice))
] {
    let k = submodule.kernel(twice);
    let z = submodule.zero(integers);
    let inside = submodule.le_inter(z, p, k,
        _ => h => Id.transport(p.contains, Id.reverse(h), p.zero), _ => h => Id.map(twice.apply, h));
    let trivial = submodule.kernel_of_injective(twice, injective);
    span.transfer(span.zero_basis(integers), submodule.inter(p, k), inside, x => h => trivial(x)(h.snd))
}

# Doubling a submodule, for instance the even integers, preserves its basis size.
fn double_size[I: Type@<0>, J: Type@<0>](
    p: submodule.Submodule[Int, ring.integers.base, integers],
    b: span.BasisOf[I, Int, ring.integers.base, integers, p],
    c: span.BasisOf[J, Int, ring.integers.base, integers, submodule.image(twice, p)]
) -> (finite.size(c.indices.rows) ~= finite.size(b.indices.rows)) {
    rank_nullity.restricted_formula(ring.integers, ring.int_comm, integer.one_ne_zero,
        integers, integers, twice, p, trivial_kernel(p), c, b)
}

pub fn test_two_preimages() -> Bool {
    let p = submodule.whole(plane);
    let first = submodule.hit(read_first, p, finite.pair(-3, 4), ());
    let second = submodule.hit(read_first, p, finite.pair(-3, 9), ());
    let b = evens();
    let a = b.express(-6, first);
    let c = b.express(-6, second);
    if a.coeff(()) == -3 { c.coeff(()) == -3 } else { false }
}

fn chosen_vector[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m],
    c: span.BasisOf[I, R, s, n, submodule.image(f, p)], i: I
) -> (projection.preimages_basis(f, p, c).vector(i) ~= c.member(i).input) {
    refl(c.member(i).input)
}

fn lifted_member[I: Type@<0>, J: Type@<0>, R: Type@<0>](
    r: ring.Ring[R], m: semimodule.Left[R, r.base], n: semimodule.Left[R, r.base],
    f: linear_map.Map[R, r.base, m, n], p: submodule.Submodule[R, r.base, m],
    b: span.BasisOf[I, R, r.base, m, submodule.inter(p, submodule.kernel(f))],
    c: span.BasisOf[J, R, r.base, n, submodule.image(f, p)], j: J
) -> (rank_nullity.restricted_basis(r, m, n, f, p, b, c).member(finite.right[I, J](j)) ~= c.member(j).inside) {
    refl(c.member(j).inside)
}

# On the even integers the image of doubling is generated by four, not two.
pub fn test_restricted_basis() -> Bool {
    let p = submodule.range(read_first);
    let image = span.image_basis(twice, injective, evens());
    let b = rank_nullity.restricted_basis(ring.integers, integers, integers, twice, p, trivial_kernel(p), image);
    let h = submodule.hit(read_first, submodule.whole(plane), finite.pair(-3, 4), ());
    let i = finite.right[Empty, Unit](());
    if (image.vector(()) == 4, b.vector(i) == 2, b.member(i).input.snd == 3) { b.express(-6, h).coeff(i) == -3 } else { false }
}

# For a basis moved into an image, recover the input chosen by the inclusion, not just its image.
fn chosen_input[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s],
    k: semimodule.Left[R, s], q: submodule.Submodule[R, s, n]
](
    f: linear_map.Map[R, s, m, n], p: submodule.Submodule[R, s, m], b: span.BasisOf[I, R, s, n, q],
    forward: submodule.Included(q, submodule.image(f, p)), back: submodule.Included(submodule.image(f, p), q),
    g: linear_map.Map[R, s, k, n], inside: (y: k.V) -> submodule.image(f, p).contains(g.apply(y)),
    y: k.V, i: I, same: g.apply(y) ~= b.vector(i)
) -> (projection.lift(f, p, span.transfer(b, submodule.image(f, p), forward, back), g, inside).apply(y) ~=
    forward(b.vector(i))(b.member(i)).input) {
        let image = submodule.image(f, p);
        let c = span.transfer(b, image, forward, back);
        projection.lift_at(f, p, c, g, inside, y, i, same) >>
            Id.map(h => h.input, span.transfer_member(b, image, forward, back, i))
    }

fn kernel_twice[
    I: Type@<0>, R: Type@<0>, s: semiring.Semiring[R], m: semimodule.Left[R, s], n: semimodule.Left[R, s]
](
    f: linear_map.Map[R, s, m, n], c: span.BasisOf[I, R, s, n, submodule.range(f)],
    g: monoid.Inverses[m.V, m.add], x: m.V
) -> (projection.kernel(f, c, g).apply(projection.kernel(f, c, g).apply(x)) ~= projection.kernel(f, c, g).apply(x)) {
    projection.kernel_fixes(f, c, g, projection.kernel(f, c, g).apply(x), projection.in_kernel(f, c, g, x))
}

# A constant second component supplies pointwise preimages but is not a linear lift.
pub fn test_linear_lift() -> Bool {
    let p = submodule.whole(plane);
    let c = evens();
    let l = projection.lift(read_first, p, c, twice, x => submodule.hit(read_first, p, finite.pair(x, 9), ()));
    let v = l.apply(-3);
    if (v.fst == -3, v.snd == -9, l.apply(0).snd == 0) { c.member(()).input.snd == 3 } else { false }
}

pub fn test_complementary_projections() -> Bool {
    let c = evens();
    let h = projection.representative(read_first, c);
    let k = projection.kernel(read_first, c, semimodule.negatives(ring.integers, plane));
    let x = finite.pair(-2, 5);
    let y = h.apply(x);
    let z = k.apply(x);
    if (y.fst == -2, y.snd == -6, z.fst == 0, z.snd == 11) { k.apply(y).snd == 0 } else { false }
}

# A direct sum need not be the ambient plane: the first coordinate here must be even.
pub fn test_even_strip() -> Bool {
    let r = ring.integers;
    let axis = linear_map.pair(id_map, linear_map.zero(integers, integers));
    let line = submodule.range(read_first);
    let p = submodule.image(axis, line);
    let q = submodule.kernel(read_first);
    let a = span.image_basis(axis, (x, y, h) => Id.map(v => v.fst, h), evens());
    let unique = direct_sum.of_disjoint(r, plane, p, q, (x: finite.Pair[Int, Int]) => h =>
        finite.pair_equal(x, plane.add.unit, injective(x.fst, 0, h.snd),
            Id.map(v => v.snd, Id.reverse(h.fst.reaches))));
    let b = direct_sum.sum_basis(a, vertical(), unique);
    let u = finite.pair(-6, 0);
    let v = finite.pair(0, 5);
    let left = submodule.hit(axis, line, -6, submodule.hit(read_first, submodule.whole(plane), finite.pair(-3, 9), ()));
    let h = submodule.sum(p, q).add(u, v, submodule.le_sum_left(p, q)(u)(left),
        submodule.le_sum_right(p, q)(v)(refl(0)));
    let e = b.express(finite.pair(-6, 5), h);
    if e.coeff(finite.left[Unit, Unit](())) == -3 { e.coeff(finite.right[Unit, Unit](())) == 5 } else { false }
}

pub fn test_image_split() -> Bool {
    let c = evens();
    let d = direct_sum.of_image_basis(read_first, c, semimodule.negatives(ring.integers, plane));
    let x = finite.pair(-2, 5);
    let a = d.split(x);
    let b = projection.preimages_basis(read_first, submodule.whole(plane), c);
    let e = b.express(a.right, a.in_right);
    if (a.left.snd == 11, e.coeff(()) == -2, b.vector(()).snd == 3) { direct_sum.project(d).apply(x).snd == -6 } else { false }
}

# The tagged product keeps the basis preimages even when the input has different witnesses.
pub fn test_product_witnesses() -> Bool {
    let b = direct_sum.product_basis(evens_with(3), evens_with(-2));
    let p = submodule.whole(plane);
    let a = submodule.hit(read_first, p, finite.pair(-3, 9), ());
    let t = submodule.hit(read_first, p, finite.pair(5, 7), ());
    let e = b.express(finite.pair(-6, 10), finite.pair(a, t));
    let i = finite.left[Unit, Unit](());
    let j = finite.right[Unit, Unit](());
    if (b.member(i).fst.input.snd == 3, b.member(j).snd.input.snd == -2, e.coeff(i) == -3) {
        e.coeff(j) == 5
    } else { false }
}

pub fn test_even_kernel() -> Bool {
    let p = submodule.range(read_first);
    let q = submodule.whole(integers);
    let g = semimodule.negatives(ring.integers, integers);
    let meet = span.transfer(evens(), submodule.inter(p, q), _ => h => finite.pair(h, ()), _ => h => h.fst);
    let b = grassmann.kernel_basis(p, q, g, _ => _ => (), meet);
    let h = submodule.hit(read_first, submodule.whole(plane), finite.pair(-3, 9), ());
    let x = finite.pair(-6, 6);
    let w = finite.pair(finite.pair(h, ()), refl(0));
    let u = grassmann.kernel_le_antidiagonal(p, q, g, _ => _ => ())(x)(w);
    if (b.vector(()).snd == -2, u.input == -6, u.inside.fst.input.snd == 9) {
        b.express(x, w).coeff(()) == -3
    } else { false }
}

# Both (3, 7) and (3, -4) map to 6. Negation must carry each hidden coordinate through transport.
pub fn test_kernel_witnesses() -> Bool {
    let p = submodule.whole(integers);
    let q = submodule.range(read_first);
    let g = semimodule.negatives(ring.integers, integers);
    let back = grassmann.kernel_le_antidiagonal(p, q, g, x => h => q.scale(-1, x, h))(finite.pair(-6, 6));
    let a = submodule.hit(read_first, submodule.whole(plane), finite.pair(3, 7), ());
    let b = submodule.hit(read_first, submodule.whole(plane), finite.pair(3, -4), ());
    let u = back(finite.pair(finite.pair((), a), refl(0))).inside.snd.input;
    let v = back(finite.pair(finite.pair((), b), refl(0))).inside.snd.input;
    if (u.fst == -3, u.snd == -7, v.fst == -3) { v.snd == 4 } else { false }
}

pub fn test_split_basis() -> Bool {
    let g = semimodule.negatives(ring.integers, plane);
    let d = rank_nullity.basis_of_inverses(read_first, vertical(), evens_with(-2), g).dual;
    let x = finite.pair(-2, 5);
    let u = d.coord(finite.left[Unit, Unit](())).apply(x);
    let v = d.coord(finite.right[Unit, Unit](())).apply(x);
    if u == 1 { v == -2 } else { false }
}
