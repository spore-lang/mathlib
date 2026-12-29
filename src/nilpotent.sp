@doc.module("Nilpotent elements of a semiring, with explicit exponents witnessing vanishing.")

import dual_number;
import finite;
import fold;
import measure;
import monoid;
import power;
import ring;
import semiring;

infixr:30 ">>" = Id.compose;

## An exponent at which a power of `x` vanishes. It need not be the least such exponent.
## Exponent zero is possible only if one equals zero.
pub type Witness[R: Type@<0>, s: semiring.Semiring[R], x: R] {
    ## The number of copies of the element in the product.
    pub field exponent: Nat;
    ## The product is zero in the given semiring.
    pub field vanishes: power.pow(s.mul, x, exponent) ~= s.add.unit;
}

## Zero vanishes at exponent one, including in the trivial semiring.
pub fn zero[R: Type@<0>](s: semiring.Semiring[R]) -> Witness[R, s, s.add.unit] {
    Witness[R, s, s.add.unit] { exponent: finite.one, vanishes: power.one(s.mul, s.add.unit) }
}

## If the multiplicative identity is nilpotent, one equals zero.
pub fn one_eq_zero[R: Type@<0>, s: semiring.Semiring[R]](w: Witness[R, s, s.mul.unit]) -> (s.mul.unit ~= s.add.unit) {
    Id.reverse(power.unit(s.mul, w.exponent)) >> w.vanishes
}

## A square-zero element is nilpotent with exponent two. The element itself may be nonzero.
pub fn of_square_zero[R: Type@<0>](s: semiring.Semiring[R], x: R, h: s.mul.join(x, x) ~= s.add.unit) -> Witness[R, s, x] {
    Witness[R, s, x] { exponent: finite.next(finite.one), vanishes: power.square(s.mul, x) >> h }
}

## If a power is nilpotent, its base is nilpotent. Multiply the two exponents to obtain a witness.
pub fn of_power[R: Type@<0>, s: semiring.Semiring[R]](
    x: R, n: Nat, w: Witness[R, s, power.pow(s.mul, x, n)]
) -> Witness[R, s, x] {
    Witness[R, s, x] { exponent: n * w.exponent, vanishes: power.mul(s.mul, x, n, w.exponent) >> w.vanishes }
}

## Multiplication by a commuting factor preserves the same vanishing exponent.
pub fn mul[R: Type@<0>, s: semiring.Semiring[R], x: R](
    w: Witness[R, s, x], y: R, swap: s.mul.join(x, y) ~= s.mul.join(y, x)
) -> Witness[R, s, s.mul.join(x, y)] {
    let m = s.mul;
    let p = power.pow(m, y, w.exponent);
    Witness[R, s, m.join(x, y)] {
        exponent: w.exponent,
        vanishes: power.product(m, x, y, swap, w.exponent) >>
            Id.map(t => m.join(t, p), w.vanishes) >> s.zero_mul(p)
    }
}

fn keep_zero[R: Type@<0>](
    s: semiring.Semiring[R], x: R, y: R, z: R, swap: s.mul.join(x, y) ~= s.mul.join(y, x),
    n: Nat, killed: s.mul.join(power.pow(s.mul, x, n), z) ~= s.add.unit
) -> (s.mul.join(power.pow(s.mul, x, n), s.mul.join(y, z)) ~= s.add.unit) {
    let m = s.mul;
    let p = power.pow(m, x, n);
    Id.reverse(m.assoc(p, y, z)) >>
        Id.map(t => m.join(t, z), Id.reverse(power.commute(m, y, x, Id.reverse(swap), n))) >>
        m.assoc(y, p, z) >> Id.map(t => m.join(y, t), killed) >> s.mul_zero(y)
}

# Each term in the expansion consumes either an x or a y. Carry the remaining factor z
# so the two induction hypotheses can be used without a binomial formula.
fn kill_sum[R: Type@<0>](
    s: semiring.Semiring[R], x: R, y: R, z: R, swap: s.mul.join(x, y) ~= s.mul.join(y, x),
    a: Nat, b: Nat,
    hx: s.mul.join(power.pow(s.mul, x, a), z) ~= s.add.unit,
    hy: s.mul.join(power.pow(s.mul, y, b), z) ~= s.add.unit
) -> (s.mul.join(power.pow(s.mul, s.add.join(x, y), a + b), z) ~= s.add.unit) {
    let m = s.mul;
    let plus = s.add;
    let t = plus.join(x, y);
    match a {
        Nat.Zero {} => Id.map(v => m.join(power.pow(m, t, a + b), v), Id.reverse(m.left(z)) >> hx) >>
            s.mul_zero(power.pow(m, t, a + b)),
        Nat.Succ { previous: let i } => match b {
            Nat.Zero {} => Id.map(v => m.join(power.pow(m, t, a + b), v), Id.reverse(m.left(z)) >> hy) >>
                s.mul_zero(power.pow(m, t, a + b)),
            Nat.Succ { previous: let j } => {
                let p = power.pow(m, t, a + j);
                let left = Id.map(n => m.join(power.pow(m, t, n), m.join(x, z)), measure.next_left(i, j)) >>
                    kill_sum(s, x, y, m.join(x, z), swap, i, b,
                        Id.reverse(m.assoc(power.pow(m, x, i), x, z)) >> hx,
                        keep_zero(s, y, x, z, Id.reverse(swap), b, hy));
                let right = kill_sum(s, x, y, m.join(y, z), swap, a, j,
                    keep_zero(s, x, y, z, swap, a, hx), Id.reverse(m.assoc(power.pow(m, y, j), y, z)) >> hy);
                m.assoc(p, t, z) >> Id.map(v => m.join(p, v), s.add_mul(x, y, z)) >>
                    s.mul_add(p, m.join(x, z), m.join(y, z)) >>
                    Id.map(v => plus.join(v, m.join(p, m.join(y, z))), left) >>
                    plus.left(m.join(p, m.join(y, z))) >> right
            }
        }
    }
}

## Two commuting nilpotents have nilpotent sum. The sum of their exponents suffices.
pub fn add[R: Type@<0>, s: semiring.Semiring[R], x: R, y: R](
    u: Witness[R, s, x], v: Witness[R, s, y], swap: s.mul.join(x, y) ~= s.mul.join(y, x)
) -> Witness[R, s, s.add.join(x, y)] {
    let m = s.mul;
    let t = s.add.join(x, y);
    let n = u.exponent + v.exponent;
    Witness[R, s, t] {
        exponent: n,
        vanishes: Id.reverse(m.right(power.pow(m, t, n))) >>
            kill_sum(s, x, y, m.unit, swap, u.exponent, v.exponent,
                m.right(power.pow(m, x, u.exponent)) >> u.vanishes,
                m.right(power.pow(m, y, v.exponent)) >> v.vanishes)
    }
}

## In a commutative semiring, a sum is nilpotent if every listed summand is.
## Only occurrences in `xs` need witnesses. Repetitions are included, and the empty sum is zero.
pub fn sum[I: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], comm: monoid.Commutative(s.mul), xs: List[I], f: I -> R,
    member: (i: I, h: finite.Member[I, xs, i]) -> Witness[R, s, f(i)]
) -> Witness[R, s, fold.product(s.add, xs, f)] {
    fold.closed(s.add, x => Witness[R, s, x], zero(s), (x, y, hx, hy) => add(hx, hy, comm(x, y)), xs, f, member)
}

fn Kills[I: Type@<0>, R: Type@<0>](s: semiring.Semiring[R], xs: List[I], f: I -> R, z: R) -> Type@<0> {
    fold.All(xs, i => s.mul.join(z, f(i)) ~= s.add.unit)
}

fn multiple[I: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], xs: List[I], f: I -> R, t: R, z: R, h: Kills(s, xs, f, z)
) -> Kills(s, xs, f, s.mul.join(t, z)) {
    match xs {
        List.Empty {} => (),
        List.Item { value: let i, rest: let tail } => {
            let e: finite.Pair[s.mul.join(z, f(i)) ~= s.add.unit, Kills(s, tail, f, z)] = h;
            let a = s.mul.assoc(t, z, f(i)) >> Id.map((v: R) => s.mul.join(t, v), e.fst) >> s.mul_zero(t);
            finite.pair(a, multiple(s, tail, f, t, z, e.snd))
        }
    }
}

# If z already kills the tail and p^n * z vanishes, transfer the exponent from p to q.
# At the successor step the induction hypothesis makes q^k * z kill p as well as the tail.
fn lower[I: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], comm: monoid.Commutative(s.mul), x: I, xs: List[I], f: I -> R, q: R,
    kill: (z: R, h: Kills(s, List[I].Item { value: x, rest: xs }, f, z)) -> (s.mul.join(q, z) ~= s.add.unit),
    n: Nat, z: R, tail: Kills(s, xs, f, z), zero: s.mul.join(power.pow(s.mul, f(x), n), z) ~= s.add.unit
) -> (s.mul.join(power.pow(s.mul, q, n), z) ~= s.add.unit) {
    let m = s.mul;
    let p = f(x);
    match n {
        Nat.Zero {} => zero,
        Nat.Succ { previous: let k } => {
            let a = power.pow(m, q, k);
            let y = m.join(a, z);
            let ih = lower(s, comm, x, xs, f, q, kill, k, m.join(p, z), multiple(s, xs, f, p, z, tail),
                Id.reverse(m.assoc(power.pow(m, p, k), p, z)) >> zero);
            let hit = m.assoc(a, z, p) >> Id.map(t => m.join(a, t), comm(z, p)) >> ih;
            let other = multiple(s, xs, f, a, z, tail);
            Id.map(t => m.join(t, z), comm(a, q)) >> m.assoc(q, a, z) >>
                kill(y, finite.pair(hit, other))
        }
    }
}

fn Reduce[I: Type@<0>, R: Type@<0>](s: semiring.Semiring[R], xs: List[I], f: I -> R) -> Type {
    (
        member: fold.All(xs, i => Witness[R, s, f(i)]),
        q: R, kill: (z: R, h: Kills(s, xs, f, z)) -> (s.mul.join(q, z) ~= s.add.unit)
    ) -> Witness[R, s, q]
}

fn step[I: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], comm: monoid.Commutative(s.mul), f: I -> R,
    x: I, tail: List[I], ih: Reduce(s, tail, f)
) -> Reduce(s, List[I].Item { value: x, rest: tail }, f) {
    (member, q, kill) => {
        let m = s.mul;
        let e: finite.Pair[Witness[R, s, f(x)], fold.All(tail, i => Witness[R, s, f(i)])] = member;
        let w = e.fst;
        let n = w.exponent;
        let proof = ih(e.snd, power.pow(m, q, n),
            (z, h) => lower(s, comm, x, tail, f, q, kill, n, z, h,
                Id.map(t => m.join(t, z), w.vanishes) >> s.zero_mul(z)));
        of_power[R, s](q, n, proof)
    }
}

fn common[I: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], comm: monoid.Commutative(s.mul), xs: List[I], f: I -> R
) -> Reduce(s, xs, f) {
    let m = s.mul;
    List.induct[I](ys => Reduce(s, ys, f),
        (_, q, kill) => Witness[R, s, q] {
            exponent: finite.one,
            vanishes: power.one(m, q) >> Id.reverse(m.right(q)) >> kill(m.unit, ())
        }, (x, tail, ih) => step(s, comm, f, x, tail, ih), xs)
}

## If `q` kills every common annihilator of finitely many nilpotents, then `q` is nilpotent.
## Only listed entries need be nilpotent. For the empty list the hypothesis forces `q` to be zero.
## The witness multiplies the supplied exponents and need not be minimal.
pub fn of_annihilator[I: Type@<0>, R: Type@<0>](
    s: semiring.Semiring[R], comm: monoid.Commutative(s.mul), xs: List[I], f: I -> R,
    member: (i: I, h: finite.Member[I, xs, i]) -> Witness[R, s, f(i)],
    q: R, kill: (z: R, h: (i: I, found: finite.Member[I, xs, i]) -> (s.mul.join(z, f(i)) ~= s.add.unit)) ->
        (s.mul.join(q, z) ~= s.add.unit)
) -> Witness[R, s, q] {
    let witnesses = fold.prove_all(xs, i => Witness[R, s, f(i)], member);
    common(s, comm, xs, f)(witnesses, q, (z, h) =>
        kill(z, (i, found) => fold.use_all(j => s.mul.join(z, f(j)) ~= s.add.unit, h, found)))
}

fn test_empty_annihilator() -> Bool {
    let s = semiring.naturals;
    let xs: List[Unit] = [];
    let w = of_annihilator(s, semiring.nat_comm, xs, _ => finite.one, (_, h) => match finite.not_mem_empty(h) {},
        finite.zero, (z, _) => s.zero_mul(z));
    power.pow(s.mul, finite.zero, w.exponent) == finite.zero
}

fn test_common_annihilator() -> Bool {
    let s = ring.integers.base;
    let t = dual_number.scalars(s);
    let comm = dual_number.comm(s, ring.int_comm);
    let x = dual_number.epsilon(s);
    let f = (i: Bool) => if i { t.mul.unit } else { x };
    let xs = [false, false];
    let p = (i: Bool) => Witness[finite.Pair[Int, Int], t, f(i)];
    let w = of_square_zero(t, x, dual_number.square_zero(s));
    let data: fold.All(xs, p) = finite.pair(w, finite.pair(w, ()));
    let first = finite.here(false, [false]);
    let proof = of_annihilator(t, comm, xs, f, (_, h) => fold.use_all(p, data, h), x,
        (z, h) => comm(x, z) >> h(false, first));
    let result = power.pow(t.mul, x, proof.exponent);
    if (x.snd == 1, result.fst == 0) { result.snd == 0 } else { false }
}

fn test_empty_sum() -> Bool {
    let s = semiring.naturals;
    let xs: List[Unit] = [];
    let w = sum(s, semiring.nat_comm, xs, _ => finite.one, (_, h) => match finite.not_mem_empty(h) {});
    power.pow(s.mul, fold.product(s.add, xs, _ => finite.one), w.exponent) == finite.zero
}

fn test_nonzero_sum() -> Bool {
    let s = ring.integers.base;
    let t = dual_number.scalars(s);
    let x = dual_number.epsilon(s);
    let w = of_square_zero(t, x, dual_number.square_zero(s));
    let twice = finite.pair(-2, 0);
    let y = t.mul.join(x, twice);
    let comm = dual_number.comm(s, ring.int_comm);
    let proof = add(w, mul(w, twice, comm(x, twice)), comm(x, y));
    let z = t.add.join(x, y);
    let result = power.pow(t.mul, z, proof.exponent);
    if (z.snd == -1, result.fst == 0) { result.snd == 0 } else { false }
}
