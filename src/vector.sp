import integer;
import halving;
import selection;

infixr:30 ">>" = Id.compose;

pub open static binary = selection.Scalars {
    K: Bool, zero: false, add: integer.xor, right_zero: x => refl(x)
};

pub fn dot[A: Type@<0>](rows: List[A], z: A -> Int, v: A -> Int) -> Int {
    List.induct[A](_ => Int, 0, (i, _, tail) => z(i) * v(i) + tail, rows)
}

fn parity_step(x: Int, y: Int, tail: Int) -> (
    integer.odd(x * y + tail) ~=
        (if integer.odd(x) { integer.xor(integer.odd(y), integer.odd(tail)) } else { integer.odd(tail) })
) {
    let pick = (b: Bool, flag: Bool) => if flag { integer.xor(b, integer.odd(tail)) } else { integer.odd(tail) };
    let off = Bool.induct(b => integer.xor(false, b) ~= b, refl(false), refl(true), integer.odd(tail));
    let choose = Bool.induct(b =>
        integer.xor(if b { integer.odd(y) } else { false }, integer.odd(tail)) ~= pick(integer.odd(y), b),
        off, refl(integer.xor(integer.odd(y), integer.odd(tail))), integer.odd(x));
    integer.add(x * y, tail) >> Id.map(b => integer.xor(b, integer.odd(tail)), integer.product(x, y)) >> choose
}

pub fn parity[A: Type@<0>](rows: List[A], z: A -> Int, v: A -> Int) -> (
    integer.odd(dot(rows, z, v)) ~= selection.mix(rows, binary, i => integer.odd(v(i)), i => integer.odd(z(i)))
) {
    let bits = (xs: List[A]) => selection.mix(xs, binary, i => integer.odd(v(i)), i => integer.odd(z(i)));
    List.induct[A](xs => integer.odd(dot(xs, z, v)) ~= bits(xs), integer.odd_bit(false),
        (i, tail, ih) => parity_step(z(i), v(i), dot(tail, z, v)) >>
            Id.map(b => if integer.odd(z(i)) { integer.xor(integer.odd(v(i)), b) } else { b }, ih), rows)
}

pub fn halve[A: Type@<0>](
    rows: List[A], z: A -> Int, v: A -> Int, even: (i: A) -> (integer.odd(v(i)) ~= false)
) -> (halving.shift(dot(rows, z, i => halving.half(v(i)))) ~= dot(rows, z, v)) {
    let half = (i: A) => halving.half(v(i));
    List.induct[A](xs => halving.shift(dot(xs, z, half)) ~= dot(xs, z, v), halving.double(0),
        (i, tail, ih) => {
            let term = halving.product(z(i), half(i)) >>
                Id.map(x => z(i) * x, halving.restore(v(i), even(i)));
            halving.add(z(i) * half(i), dot(tail, z, half)) >>
                Id.map(x => x + halving.shift(dot(tail, z, half)), term) >>
                Id.map(y => z(i) * v(i) + y, ih)
        }, rows)
}

fn test_empty_dot() -> Bool {
    dot[Bool]([], _ => 2, _ => -3) == 0
}

fn test_signed_dot() -> Bool {
    let z = (i: Bool) => if i { -3 } else { 2 };
    let v = (i: Bool) => if i { 5 } else { -4 };
    dot([true, false], z, v) == -23
}

fn test_even_coefficients() -> Bool {
    let z = (i: Bool) => if i { 3 } else { -2 };
    let v = (i: Bool) => if i { -6 } else { 4 };
    dot([false, true], z, i => halving.half(v(i))) == -13
}
