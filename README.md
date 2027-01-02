# Spore Mathlib

**English** · [简体中文](README.zh-CN.md)

A general-purpose mathematics library for Spore, providing computable definitions and machine-checked proofs for algebraic structures, finite sums and products, integer arithmetic, vectors, and matrices. The library has no platform dependencies and is verified with Spore `0.0.1-alpha.6`.

## Using as a Dependency

Place this repository beside your application directory and add a path dependency in `spore.toml`:

```toml
[dependencies]
mathlib = { path = "../mathlib" }
```

Import modules by name. Below, a one-row matrix computes a sum of squares in two ways: summing the squares of its entries directly, or taking the dot product of the row with itself. Both yield 13.

```spore
import finite;
import matrix;
import vector;

fn entry(_: Unit, j: Bool) -> Int { if j { -3 } else { 2 } }

fn row(j: Bool) -> Int { entry((), j) }

fn test_row_norm() -> Bool {
    let norm = matrix.frobenius_sq(finite.unit.rows, finite.bits.rows, entry);
    if Int.of_nat(norm) == 13 { vector.dot(finite.bits.rows, row, row) == 13 } else { false }
}
```

From the repository root, run `mise exec -- spore test tests/consumer/spore.toml` to check the [standalone consumer application](tests/consumer/src/main.sp). `test_row_norm` checks the example above, while `row_bound` invokes the general theorem `matrix.column_bound` verified by the type checker.

If you select only the second column, the sum of squares becomes 9. Why must the proof establish that selections have no duplicates? Selecting the second column twice gives 18, which exceeds the original 13. [`selected_bound` in the consumer app](tests/consumer/src/main.sp) supplies a selection, a test identifying chosen positions, and an injectivity proof via `finite.Embedding`, then invokes `matrix.restrict_cols`.

## Modules

| Module | Computations | Proofs |
| --- | --- | --- |
| [monoid](src/monoid.sp) | Monoids, homomorphisms, inverses, and list concatenation | `cancel_left`, `inverse_product`, `conjugate`, `map_commutator`, `map_div_eq_unit` |
| [int_add](src/int_add.sp) | Additive group of signed integers | `induct` from zero in both directions; `comm`, `assoc`, `inverse` across zero |
| [power](src/power.sp) | Natural powers in monoids and integer powers in groups | `add`, `signed_add`, `map_signed`; `unique` proves an additive integer-group homomorphism is determined by the image of one |
| [semiring](src/semiring.sp) | Semirings, unital homomorphisms, and the natural semiring | `left`, `right` turn multiplication into additive homomorphisms; `square_add` expands `(a + b)^2`; `cast_unique` proves uniqueness of the map from `Nat` |
| [ring](src/ring.sp) | Rings, subtraction, and the ring of integers | `neg_mul_neg`, `map_sub`, `int_comm`; `cast_unique` proves uniqueness of the map from `Int` |
| [fields](src/fields.sp) | Division with nonzero denominator witness, binary field, and mod-2 integer homomorphism | `div_unique`, `div_add_div`, `div_mul_div`, `map_div`, `injective` |
| [dual_number](src/dual_number.sp) | Addition, multiplication, and square-zero variable ε for dual numbers | `comm`, `square_zero` |
| [nilpotent](src/nilpotent.sp) | Nilpotent elements and nilpotency-index witnesses | `of_power`, `mul`, `add`, `sum`, `of_annihilator`, `one_eq_zero` |
| [equality](src/equality.sp) | Decidable equality on products, disjoint unions, and lists, transportable along isomorphisms | `diagonal` proves self-hit, `reflects` recovers equality from hits; `member` locates an index in a full enumeration |
| [fold](src/fold.sp) | List-ordered and row-ordered products, extending homomorphisms from singleton images | `append`, `either`, `map`, `exchange`, `single`, `closed`, `erase_unit`; `prove_all` and `use_all` index witnesses, `tabulate_at` recovers a witness by index |
| [reindex](src/reindex.sp) | Constructing enumerations from multiplicity proofs and summing per-value contributions | `histogram`, `same_counts`, `product_iso`, `sum_iso`, `size_iso` |
| [finite](src/finite.sp) | Counting, natural sums, product/sum enumerations, isomorphism relabeling, and injective selection | `product_size`, `either_size`, `sum_image`, `sum_pull`, `size_erase` |
| [measure](src/measure.sp) | Selecting an element of a nonempty list whose weight does not exceed the average | `Choice.listed`, `Choice.bound`, `sum_bound`, `zero_budget`, `sum_injective` |
| [selection](src/selection.sp) | Accumulating coefficients selected by a boolean predicate | `read_count` allows duplicates; `read_back` requires the target to hit once |
| [integer](src/integer.sp) | Parity, absolute value, and squaring for signed integers | `add`, `product` parity laws, `one_ne_zero` non-triviality of `Int`, `square_zero` deducing `x = 0` from `x^2 = 0` |
| [integer_order](src/integer_order.sp) | Ordering, translation, addition/subtraction, and squaring on signed integers | `subtract_bound` flips order on the subtrahend, `square_bound` proves squaring preserves order on nonnegative integers |
| [halving](src/halving.sp) | Doubling and truncation-toward-zero halving on integers | `restore` recovers even integers, `descend` proves an integer that can be halved exactly forever must be zero |
| [semimodule](src/semimodule.sp) | Left semimodules, product semimodules, and finite linear combinations | `combine_zero_of_mem`, `combine_either`, `combine_cons`, `combine_congr`, `combine_coeff_congr`, `combine_single`, `combine_add`, `scale_combine`; additive inverses over a ring via `-1` |
| [linear_map](src/linear_map.sp) | Composition, pointwise ops, projections, and copairing of linear maps | `map_combine`, `unique`, `copair`, `copair_unique`, `addition`, `antidiagonal`; `scale` only requires the scalar to commute with others |
| [submodule](src/submodule.sp) | Subsemimodules, intersection, sum, direct product, kernel, and image with preimage witness | `le_inter`, `sum_le`, `sum_mono`, `product`, `sum_le_image_add`, `image_add_le_sum`, `image_le`, `le_preimage`, `range_le_kernel`, `injective_of_kernel` |
| [span](src/span.sp) | Spanned submodules, expansion coefficients, and finite bases `BasisOf` | `le`, `concat`, `split`, `generated_basis`, `ext`, `map_spans`, `map_independent`, `independent_of_zero`, `basis`, `pull_coord`, `transfer`, `transfer_member`, `image_basis` |
| [coordinates](src/coordinates.sp) | Dual families, finite bases, and extending linear maps from images of basis vectors | `recover`, `independent`, `lift_dual`, `extend_at`, `extend_unique`, `ext` |
| [bilinear](src/bilinear.sp) | Bilinear maps, two-element dot product, and 2×2 determinant | `fix_left`, `fix_right` yield linear maps; `alternate_self` proves alternating maps vanish on the diagonal; `det_pair_apply` computes 2×2 determinants |
| [matmul](src/matmul.sp) | Matrix addition, multiplication, row-vector multiplication, and trace over semirings | `assoc`, `identity_mul`, `mul_identity`, `map_mul`, `TrivialLeftKernel`, `trace_mul` |
| [representation](src/representation.sp) | Matrix representations of linear maps, realizing maps from matrices, and change of basis | `matrix_realize`, `realize_matrix`, `compose`, `change_inverse`, `trace_eq`, `size_eq` |
| [elimination](src/elimination.sp) | Division-free row elimination | `clear_at` clears the target entry to zero; `clear_combine` and `clear_mul` track vector and matrix products |
| [dimension](src/dimension.sp) | Bounding independent families against generators, matrix factorizations, and basis invariance | `independent_le_generators`, `row_factor_bound`, `basis_size_eq`, `injective_bound`, `surjective_bound`, `submodule_le`, `submodule_size_eq`, `direct_sum_size` |
| [projection](src/projection.sp) | Linear lifts from an image basis, representative projections, and kernel projections | `map_lift`, `lift_unique`, `lift_at`, `idempotent`, `in_kernel`, `kernel_fixes`, `decompose_unique`, `preimages_basis` |
| [direct_sum](src/direct_sum.sp) | Internal direct sums of submodules, complementary projections, sum bases, and product bases | `disjoint`, `of_disjoint`, `project_unique`, `of_idempotent`, `of_image_basis`, `sum_basis`, `product_independent`, `product_basis` |
| [rank_nullity](src/rank_nullity.sp) | Assembling a basis for the domain or a submodule from kernel and image bases | `basis`, `restricted_basis` build bases; `formula`, `restricted_formula` prove the rank–nullity theorem |
| [grassmann](src/grassmann.sp) | Independent-family bounds in sums of submodules, adapted bases, and Grassmann's formula | `independent_le_sum`, `kernel_basis`, `image_basis`, `adapted_basis`, `adapted_left`, `adapted_right`, `formula` |
| [vector](src/vector.sp) | Integer dot products | `parity` computes the least significant bit of a dot product, `halve` handles an even-coefficient vector |
| [matrix](src/matrix.sp) | Column squared norms, Frobenius squared norm, and nonzero-column bounds on integer matrices | `column_bound` bounds nonzero columns, `one_per_column` sums indicator matrices with one 1 per column |

## Partitioning and Selection

- `finite.pairs(xs, ys)` iterates `ys` for each item of `xs`, preserving duplicates on both sides. `measure.sum_pairs` expresses a sum over pairs as a double sum, and `measure.exchange` swaps summation order. Because `finite.subtotal` and `finite.sum` reduce to the same expression, [`sum_by_column` in the consumer app](tests/consumer/src/main.sp) writes the law directly with nested `finite.sum`.
- `matrix.transpose_sq` proves transposition preserves the Frobenius squared norm. `row_blocks` and `col_blocks` partition along the first row or column index and prove the block sums equal the whole.
- `matrix.restrict_rows` and `restrict_cols` prove injective selection never increases the Frobenius squared norm. The selected axis uses an `Enumeration`, while the other axis can be an arbitrary list with duplicates. `pad_rows` pairs each row with secondary indices and preserves the squared norm when only one position per group keeps the original row and others are zero.

## Usage Boundaries

- `pub` exports a name; `open` lets cross-module proofs unfold its definition. For example, `finite.sum` and `selection.mix` are `open`, whereas `integer.odd` and `halving.half` remain opaque across modules. [`restore_negated_double` in the consumer app](tests/consumer/src/main.sp) uses `integer.opposite` and `integer.double` to prove a negated even integer stays even before calling `halving.restore`.
- `List` values may contain duplicates, and sums or dot products count elements with multiplicity. `Enumeration.once` requires each predicate identifying an element to hit exactly once, without assuming decidable equality for every type.
- From `a ≤ b ≤ c` it follows that `(b − a)² ≤ (c − a)²`. [`squared_span` in the consumer tests](tests/consumer/src/main.sp) proves `0 ≤ b − a` before comparing differences and squares; you cannot square both sides of a signed inequality directly (for instance `−3 ≤ 1`, yet `9 > 1`).
- `measure.below_average(fallback, xs, weight)` returns `fallback` only when `xs` is empty. When nonempty, `listed` proves the list splits at the chosen item and `bound` proves `weight(choice) * length(xs) <= sum(xs, weight)`.
- `matrix.frobenius_sq` returns the sum of squared entries (without taking a square root). Row and column index types may differ, and duplicate indices count repeatedly. General field-rank theories and real norms are not included.

## How Many Numbers Can One Proof Cover?

Substituting `3` into `x² + x + 1` gives `3² + 3 + 1 = 13`. Reducing `3` mod 2 to `1` first gives `1`. Both results agree modulo 2 because reduction preserves addition, multiplication, and `1`.

```spore
import fields;
import finite;
import ring;
import semiring;

fn test_reduce() -> Bool {
    let h = semiring.compose(fields.parity, ring.of_nat);
    let three = finite.next(finite.next(finite.one));
    let b = h.apply(three);
    let s = fields.bits.scalars.base;
    if h.apply(three * three + three + finite.one) {
        s.add.join(s.add.join(s.mul.join(b, b), b), s.mul.unit)
    } else { false }
}
```

[`map_quadratic` in the consumer app](tests/consumer/src/algebra.sp) proves this equation for **every** unital semiring homomorphism and input. When picking an interface:

- `power.pow` requires only a monoid; `power.signed` allows negative exponents and requires inverses. In an additive group, powers represent integer multiples, and associativity of [integer multiplication](src/ring.sp) follows from homomorphisms preserving multiples.
- `semiring.Semiring` does not assume commutative multiplication. Expanding a power of a product takes an explicit proof that the two elements commute. Apply `additive` or `multiplicative` to a `semiring.Hom` to reuse `fold.map` and `power.map`.
- `semiring.cast` and `ring.cast` are the unique unital homomorphisms from `Nat` and `Int`, though not necessarily injective (in the binary field, `2` and `0` map to the same element). `fields.injective` requires the **source** to be a field with decidable equality and the **target** to be a semiring where `0 ≠ 1`; `Int -> Bool` does not satisfy that premise.

Comparing against Rattle/AnTT's [Start](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/examples/src/Start.antt), [Algebra](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/examples/src/Algebra.antt), and [Arithmetic](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/examples/src/Arithmetic.antt), the standalone consumer app also proves:

- `conj_mul` and `comm_of_sq`: conjugation preserves multiplication; if every element squares to the unit, multiplication is commutative.
- `commutator_mem_ker` and `map_quadratic`: commutators map to the identity under any homomorphism into a commutative monoid; unital semiring homomorphisms preserve the quadratic expression above.
- `nat_ring` and `cast_down`: expanding `(a + b)²` in `Nat`; mapping `m * n + 1` into an arbitrary semiring. `odd_next` and `nat_linear` use parity bits to prove the successor of an odd natural is even and any natural satisfying `a + 2 * b = 7` is odd.

These proofs import no external proof terms. `cast_down` targets an abstract semiring rather than concrete reals, and parity uses `Bool` rather than remainders; no real numbers or equivalence proofs between the two encodings are constructed here.

## Can Two Vector Images Determine the Entire Map?

Suppose a linear map on the integer plane sends `(1, 0)` to `(1, 0)` and `(0, 1)` to `(3, 1)`. Because `(2, −3)` is twice the first basis vector minus three times the second, its image must be `(2, 0) − (9, 3) = (−7, −3)`.

```spore
import coordinates;
import finite;
import ring;
import semimodule;

fn test_from_columns() -> Bool {
    let s = ring.integers.base;
    let b = coordinates.plane(s);
    let column = (i: Bool) => if i { finite.pair(3, 1) } else { finite.pair(1, 0) };
    let f = coordinates.extend(b.dual, semimodule.plane(s), column);
    let v: finite.Pair[Int, Int] = f.apply(finite.pair(2, -3));
    if v.fst == -7 { v.snd == -3 } else { false }
}
```

Two distinct questions arise here:

- **Existence:** `coordinates.Dual` provides a family of vectors and linear coordinate maps isolating each of them. `recover` proves coefficients can be read back from linear combinations; `extend` constructs the linear map and `extend_at` proves it sends each basis vector to its assigned image.
- **Uniqueness:** Fixing only the image of `(1, 0)` leaves both the identity map and projection onto the first axis valid, even though they disagree on `(3, 4)`. `Basis.expand` additionally ensures every vector in the space reconstructs from those coordinates, letting `extend_unique` prove pointwise uniqueness.

The [standalone consumer app](tests/consumer/src/operators.sp) also builds the same shear map from projections and scaling; `shear_from_columns` proves both constructions agree for any semiring, parameter, and input (without assuming commutativity, the second coordinate multiplies the parameter on the **right**). `shear_kernel` proves the kernel is trivial, and `shear_injective` deduces injectivity over a ring.

The same app checks composition of linear maps, operator subtraction, bilinear expansion, and the 2×2 determinant of the shear matrix. Neither general bases for arbitrary semimodules nor general dimension or n×n determinants are assumed.

## Does Spanning Make a Basis?

`2` and `3` generate every integer: `3 − 2 = 1`, and multiplying both sides by `x` yields `x`. Yet `1 = 2 × 2 − 3` as well, giving two distinct coefficient choices for the same element. So `{2, 3}` **spans** `Int` without forming a basis.

`span.generated` witnesses membership in a spanned submodule via coefficients and an equality. Below we form `1` and scale it to express any integer—for example, `−7 = 7 × 2 − 7 × 3`:

```spore
import equality;
import finite;
import ring;
import semimodule;
import span;

static m = semimodule.regular(ring.integers.base);
fn v(i: Bool) -> Int { if i { 3 } else { 2 } }

fn cover() -> span.Spans(m, finite.bits, v) {
    let p = span.generated(m, finite.bits, v);
    let two = span.generator(m, finite.bits, equality.bits, v, false);
    let three = span.generator(m, finite.bits, equality.bits, v, true);
    let one = p.add(-2, 3, p.scale(-1, 2, two), three);
    x => {
        let h = p.scale(x, 1, one);
        span.Expression[Bool, Int, ring.integers.base, m, finite.bits, v, x] {
            coeff: h.coeff, expands: Id.compose(h.expands, ring.integers.base.mul.right(x))
        }
    }
}

fn test_cover() -> Bool {
    let c = cover()(-7).coeff;
    if (c(false) == 7, c(true) == -7) { semimodule.combine(m, finite.bits.rows, c, v) == -7 } else { false }
}
```

To build a basis from a vector family, supply decidable index equality, `span.Spans`, and `span.Independent`, then call `span.basis`. Why is a separate linearity proof for coordinate extraction unnecessary? Adding two vectors' coefficients termwise gives a representation of their sum; by uniqueness, it equals the chosen coordinates of the sum (and similarly for zero and scaling).

The [consumer app](tests/consumer/src/generators.sp) constructs a basis from `(1, 1)` and `(0, 1)`: `test_diagonal` reads coordinates `(−3, 8)` for `(−3, 5)` and reconstructs the vector via `coordinates.synthesize`. Two counterexamples illustrate why hypotheses cannot be dropped:

- **Is checking zero combinations enough?** Over a ring, `span.independent_of_zero` suffices because two coefficient vectors can be subtracted. Over `Nat`, two generators equal to `1` only represent `0` as `(0, 0)`, yet both `(1, 0)` and `(0, 1)` represent `1` (`trivial_naturals` vs. `not_independent`).
- **Does linear independence imply a dual family?** In `Int`, the singleton `2` is linearly independent, yet every `Int`-linear map sends `2` to an even integer and can never read back `1` (`independent_two` vs. `no_reader`). Even without coordinate maps, `span.ext` proves two linear maps agreeing on generators agree on their span.

## Which Matrix Entries Change Under a Change of Basis?

Continuing with the shear, switch the plane basis to `(1, 0)` and `(3, 1)`. The vector `(2, −3)` has new coordinates `(11, −3)` because `11 × (1, 0) − 3 × (3, 1) = (2, −3)`.

`representation.matrix` places the image of each source basis vector as a **row**, multiplying input coordinates on the left. Even over noncommutative scalars, composing `f` then `g` multiplies their matrices in order; change of basis is just representing the identity map across two bases.

Now take `(x, y) ↦ (2x, x)`. In the standard basis its rows are `(2, 1)` and `(0, 0)`. In the new basis, the first image has coordinates `(−1, 1)` and the second image `(6, 3)` has `(−3, 3)`. The diagonal entries change from `2, 0` to `−1, 3`, while their sum—the **trace**—remains `2`.

Why is trace invariant? Whenever rectangular matrices `A` and `B` can multiply in both orders, `tr(A · B)` and `tr(B · A)` sum `Aᵢⱼ Bⱼᵢ` and `Bⱼᵢ Aᵢⱼ` respectively. Whenever scalars commute, those sums agree even if the two square products have different sizes:

```spore
import finite;
import matmul;
import ring;

fn test_rectangular_trace() -> Bool {
    let s = ring.integers.base;
    let a = (_: Unit, j: Bool) => if j { -3 } else { 2 };
    let b = (i: Bool, _: Unit) => if i { 5 } else { -4 };
    let small = matmul.mul(s, finite.bits.rows, a, b);
    let large = matmul.mul(s, finite.unit.rows, b, a);
    if small((), ()) == -23 { matmul.trace(s, finite.bits.rows, large) == -23 } else { false }
}
```

Take `A` as the old-to-new coordinate change and `B` as applying the linear map in new coordinates and converting back: `A · B` and `B · A` are the matrices of the same endomorphism in the two bases. `representation.trace_eq` proves basis-invariance over commutative semirings without assuming equal sizes upfront.

For the identity map, trace sums `1` once per basis vector. [`plane_size` in the consumer app](tests/consumer/src/matrices.sp) proves every finite basis of `Int²` has size 2 using injectivity of `Nat -> Int`. Over the binary field where `2 = 0`, `test_characteristic_two` verifies that the trace of the 2D identity map is `0`, so trace alone cannot read off dimension.

## What When the Trace Cannot Read Off Dimension?

Over the binary field, both the 2D plane and the 0D space have identity trace `0`. Why must every basis of the plane still have two vectors?

If a 1-vector basis existed, converting to and from its coordinates would factor the 2×2 identity matrix through a 2×1 matrix times a 1×2 matrix. `dimension.identity_bound` rules out such a factorization, and swapping the two bases rules out any basis larger than 2.

[`binary_size` in the consumer app](tests/consumer/src/dimensions.sp) proves this for **any** finite basis rather than enumerating candidates:

```spore
import coordinates;
import dimension;
import fields;
import finite;
import semimodule;

fn binary_size[I: Type@<0>](
    b: coordinates.Basis[I, Bool, fields.bits.scalars.base, semimodule.plane(fields.bits.scalars.base)]
) -> (finite.size(b.dual.indices.rows) ~= finite.next(finite.one)) {
    let f = fields.bits;
    let s = f.scalars.base;
    dimension.basis_size_eq(f.scalars, f.comm, f.distinct, semimodule.plane(s), b, coordinates.plane(s))
}
```

[Division-free elimination](src/elimination.sp) also holds over rings with zero divisors. Suppose `A · B = w · I` with fewer inner columns than rows. Any coefficient row `c` with `c · (A · B) = 0` yields `cᵢ · w = 0` column-by-column; the general proof shows such a `w` must be **nilpotent** (some power vanishes), forcing `1 = 0` when `w = 1`.

"Nilpotent" cannot be strengthened to "zero": `test_short_factorization` nests two [dual-number](src/dual_number.sp) constructions so `x² = y² = 0` while `xy ≠ 0`. Multiplying column `(x, y)` by row `(y, x)` gives `xy · I₂`, and the test verifies the nilpotency exponent returned by the proof.

- Not a basis yet? If a finite list spans every vector of a dual family, `dimension.dual_le_generators` bounds its length (`generator_bound` applies this to dual numbers over the binary field, which have zero divisors yet still need at least two generators for a plane).
- Comparing a dual family directly to a basis uses `dimension.dual_le_basis`; the dual family needs no spanning witness, while mere linear independence does not construct a dual family.
- Across a linear map, `coordinates.lift_dual` pulls a dual family back along chosen preimages; `dimension.dual_le_range_generators` bounds its size from generators of the source, and `dimension.surjective_bound` proves a surjection's target basis cannot exceed the source basis (requiring no linear section).
- Given two finite bases over any nontrivial commutative ring (including positive characteristic and zero divisors, without decidable scalar equality), `dimension.basis_size_eq` proves equal size.
- Over a commutative semiring where `Nat` injects, `representation.size_eq` applies. None of these results assume every module has a basis or construct one.

## Bounding Independent Vectors Without Coordinate Readers

In `Int²`, `(2, 0)` and `(0, 2)` are linearly independent (`2x = 2y = 0` implies `x = y = 0`), yet no `Int`-linear map reads `1` from `(2, 0)`. Can both rows be integer multiples of a single row vector?

If so, the 2×n matrix factors as a 2×1 column times a 1×n row—for instance, scaling `(7, −4)` by `2` and `3` gives `(14, −8)` and `(21, −12)`, where `-3 * row₀ + 2 * row₁ = 0`. `one_slot` below proves no such factorization can have a trivial left kernel, for any column type `K`:

```spore
import dimension;
import equality;
import fields;
import finite;
import integer;
import matmul;
import ring;

fn one_slot[K: Type@<0>](
    a: (Bool, Unit) -> Int, b: (Unit, K) -> Int,
    independent: matmul.TrivialLeftKernel(ring.integers.base, finite.bits,
        matmul.mul(ring.integers.base, finite.unit.rows, a, b))
) -> Empty {
    let c = matmul.mul(ring.integers.base, finite.unit.rows, a, b);
    let bound = dimension.row_factor_bound(ring.integers, ring.int_comm,
        integer.one_ne_zero, equality.bits, finite.bits,
        finite.unit.rows, a, b, c, (i, k) => refl(c(i, k)), independent);
    fields.bits.distinct(Id.reverse(bound))
}

fn test_relation() -> Bool {
    let s = ring.integers.base;
    let a = (i: Bool, _: Unit) => if i { 3 } else { 2 };
    let b = (_: Unit, j: Bool) => if j { -4 } else { 7 };
    let c = matmul.mul(s, finite.unit.rows, a, b);
    let y = matmul.row_mul(s, finite.bits.rows, i => if i { 2 } else { -3 }, c);
    if (c(false, false) == 14, c(true, true) == -12, y(false) == 0) { y(true) == 0 } else { false }
}
```

[`doubled_bound` in the consumer app](tests/consumer/src/generators.sp) applies this to `2 · I` of any finite order: multiplying by `2 · I` doubles every coordinate, and injectivity of doubling yields a trivial left kernel, forcing any factorization to have at least as many inner slots as rows.

How does the proof avoid division? Suppose every row expands over a shorter generating list, and multiplying any zero combination's coefficients by `q` yields zero:

1. Pick a coefficient `p` in the first row's expansion, and eliminate that generator from each remaining row by scaling by `p` and subtracting a multiple of the first row. Any zero combination of the reduced rows lifts to one of the originals with tail coefficients scaled by `p`, so `p · q` satisfies the hypothesis on one fewer generator; by induction every `p · q` is nilpotent.
2. Any `z` annihilating all `p · q` annihilates `q` times the first row, giving a zero combination and hence `z · q² = 0` (also trivially when the generating list is empty).
3. By the [common annihilator lemma](src/nilpotent.sp), an element annihilating every common annihilator of finitely many nilpotents is nilpotent; thus `q²` and hence `q` is nilpotent.

For a linearly independent family, take `q = 1`: in a nontrivial ring no power of `1` is zero, so no shorter generating list exists. Choose the interface matching your witnesses:

- **Vectors:** `dimension.independent_le_generators` requires only expansions of those independent vectors (not spanning the whole module); `dimension.independent_le_basis` compares directly against a basis. Both require decidable equality only on the independent family's index type.
- **Linear maps:** `dimension.injective_bound` proves injectivity preserves finite basis bounds without a linear left inverse; `dimension.independent_le_range_generators` pulls back an independent family in the target along preimages to bound it by the source generators.
- **Matrices:** `dimension.row_bound` proves independent rows never outnumber columns, and `dimension.row_factor_bound` bounds the inner width of any factorization. Both require `matmul.TrivialLeftKernel`; nonzero rows alone are insufficient (the 1×1 matrix `[ε]` in [the consumer dimensions tests](tests/consumer/src/dimensions.sp) is nonzero, yet `ε² = 0`).

These bounds hold over any nontrivial commutative ring without decidable scalar equality; they neither compute a maximal independent subset nor return matrix rank.

### How Many Rows and Columns Reconstruct the Whole Matrix?

Suppose two chosen rows restrict on two chosen columns to `(1, 0)` and `(0, 1)`. Any row in their span reading `(7, 5)` on those columns must have coefficients `7` and `5`. When every row lies in their span, the chosen columns times the chosen rows equal the original matrix.

[`skeleton.recover` and `skeleton.reconstruct`](src/skeleton.sp) prove both steps for any finite-order identity submatrix over any semiring (the spanning assumption is essential: the top-left `1` of `I₂` does not span the second row). Over any nontrivial commutative ring, `skeleton.factor_bound` restricts any factorization to that identity submatrix and proves its inner width is at least the submatrix order—no spanning assumption needed. The [sampling consumer tests](tests/consumer/src/sampling.sp) reconstruct a matrix labeled by arbitrary integers from two columns times two rows and refute a 1-slot factorization.

## Assembling a Basis from Kernel and Image

Project `(x, y)` in `Int²` to `y`. Knowing the image is `5` does not recover the point—`(0, 5)` and `(15, 5)` differ horizontally, and all points sent to `0` form the **kernel** (the horizontal axis, spanned by `(1, 0)`).

The **image** is all of `Int` (spanned by `1`). Pick any preimage for `1`, say `(3, 1)`. To express `(−2, 5)`, match its projection with `5 × (3, 1)`, leaving `(−17, 0)` in the kernel:

> `(−2, 5) = −17 × (1, 0) + 5 × (3, 1)`.

Why are coefficients unique? Projecting the equation fixes the second coefficient at `5`, and subtracting `5 × (3, 1)` fixes the kernel coordinate. `rank_nullity.basis` builds the plane basis from the kernel and image bases using `Either` tags:

```spore
import coordinates;
import finite;
import linear_map;
import rank_nullity;
import ring;
import semimodule;
import span;
import submodule;

fn test_lift() -> Bool {
    let s = ring.integers.base;
    let m = semimodule.regular(s);
    let plane = semimodule.plane(s);
    let f = linear_map.second(m, m);
    let axis = linear_map.pair(linear_map.identity(m), linear_map.zero(m, m));
    let line = span.whole_basis(coordinates.regular(s));
    let horizontal = span.image_basis(axis, (_, _, h) => Id.map((p: finite.Pair[Int, Int]) => p.fst, h), line);
    let b = span.transfer(horizontal, submodule.kernel(f),
        submodule.range_le_kernel(axis, f, _ => refl(0)),
        (v: finite.Pair[Int, Int]) => h => submodule.Hit[Int, s, m, plane, axis, submodule.whole(m), v] {
            input: v.fst, inside: (), reaches: finite.pair_equal(axis.apply(v.fst), v, refl(v.fst), Id.reverse(h))
        });
    let c = span.transfer(line, submodule.range(f),
        y => _ => submodule.hit(f, submodule.whole(plane), finite.pair(3, y), ()), _ => _ => ());
    let d = rank_nullity.basis(ring.integers, plane, m, f, b, c).dual;
    let v = finite.pair(-2, 5);
    let x = d.coord(finite.left[Unit, Unit](())).apply(v);
    let y = d.coord(finite.right[Unit, Unit](())).apply(v);
    if x == -17 { y == 5 } else { false }
}
```

The preimage chooser `y ↦ (3, y)` does not even send `0` to `0`; only one preimage per image basis vector is needed, not a linear section. In the [consumer tests](tests/consumer/src/generators.sp), `(x, y) ↦ 2x` has the even integers as image (basis `2`), and `test_two_preimages` checks that preimages `(−3, 4)` and `(−3, 9)` of `−6` both give coordinate `−3`; because that coordinate reader does not extend linearly to all of `Int`, `span.BasisOf` asks for expansion only on vectors carrying membership witnesses.

- **Building bases:** Given finite bases of kernel and image, `rank_nullity.basis_of_inverses` needs only additive inverses in the domain (supplied over a ring via `-1` in `rank_nullity.basis`). For a submodule `P`, `restricted_basis` intersects `P` with the kernel via `submodule.inter` and restricts the image to `P`.
- **Comparing lengths:** Over a nontrivial commutative ring, `dimension.submodule_le` and `submodule_size_eq` compare any two finite bases of the same submodule without needing a basis for the ambient module. Comparing the assembled basis to a domain basis proves **rank + nullity = domain dimension** (`rank_nullity.formula`, or `rank_nullity.restricted_formula` on `P`). Since submodules over general rings need not have bases, both formulas take all three bases explicitly.

## Extracting the Kernel Component Without Knowing a Kernel Basis

Keep `f(x, y) = y`. Picking `(3, y)` directly as a representative fails linearity because `0 ↦ (3, 0)`. Instead, fix the preimage `(3, 1)` for the image basis vector `1` and take linear combinations by coordinate, sending `5` to `5 × (3, 1) = (15, 5)`.

`projection.representative` sends `(−2, 5)` to `(15, 5)`, and `projection.kernel` returns the difference `(−17, 0)`, without needing a basis for the kernel (or knowing whether one exists):

```spore
import coordinates;
import finite;
import linear_map;
import projection;
import ring;
import semimodule;
import span;
import submodule;

fn test_components() -> Bool {
    let s = ring.integers.base;
    let m = semimodule.regular(s);
    let plane = semimodule.plane(s);
    let f = linear_map.second(m, m);
    let p = submodule.whole(plane);
    let line = span.whole_basis(coordinates.regular(s));
    let c = span.transfer(line, submodule.range(f),
        y => _ => submodule.hit(f, p, finite.pair(3, y), ()), _ => _ => ());
    let h = projection.representative(f, c);
    let k = projection.kernel(f, c, semimodule.negatives(ring.integers, plane));
    let x = finite.pair(-2, 5);
    let u = k.apply(x);
    let v = h.apply(x);
    if (u.fst == -17, u.snd == 0, v.fst == 15) { v.snd == 5 } else { false }
}
```

Why are the components unique? If `x = u + v` with `u` in the kernel and `v` a linear combination of the chosen preimages, applying `f` leaves `f(v)`, whose coordinates in the image basis are unique; those coefficients fix `v` and therefore `u` (`projection.decompose_unique`). Uniqueness is relative to the chosen preimage span: choosing `(0, 1)` instead splits `(−2, 5)` as `(−2, 0) + (0, 5)`.

More generally, given `f`, a domain submodule `P`, a finite basis of `f(P)`, and pointwise preimages in `P` for every value of `g`, `projection.lift` builds a `P`-valued linear map `L` with `f(L(x)) = g(x)`. Note two subtle guarantees:

- With a fixed image basis and chosen preimages, different pointwise witnesses produce equal results: `projection.lift_eq` preserves equality of `g(x)`.
- When `g(x)` equals an image basis vector, `projection.lift_at` recovers its chosen preimage (and if the basis came from `span.transfer`, `span.transfer_member` identifies it with the forward inclusion witness).

Lifting and representatives need only a semiring; only subtracting to form the kernel component requires additive inverses in the domain (not the codomain).

## Does Zero Intersection Make Decomposition Unique?

Write `(−2, 5)` in `Int²` as a horizontal vector plus a diagonal vector. The second coordinate comes solely from the diagonal term, forcing `(5, 5)` and leaving `(−7, 0)`—computed by applying `h(x, y) = (y, y)` and subtracting from the input:

```spore
import direct_sum;
import finite;
import linear_map;
import ring;
import semimodule;

fn test_diagonal_split() -> Bool {
    let r = ring.integers;
    let m = semimodule.regular(r.base);
    let second = linear_map.second(m, m);
    let h = linear_map.pair(second, second);
    let g = semimodule.negatives(r, semimodule.plane(r.base));
    let d = direct_sum.of_idempotent(h, g, x => refl(h.apply(x)));
    let x = finite.pair(-2, 5);
    let u = direct_sum.project(direct_sum.swap(d)).apply(x);
    let v = direct_sum.project(d).apply(x);
    if (u.fst == -7, u.snd == 0, v.fst == 5) { v.snd == 5 } else { false }
}
```

Whenever an endomorphism satisfies `h(h(x)) = h(x)` and the module has additive inverses, `of_idempotent` splits every element into kernel and image components with no basis required; `project` reads the right component and `swap` reads the left.

Over a ring, equal sums of two decompositions equate the difference of left components to the negated difference of right components, placing it in both submodules; zero intersection forces uniqueness (`direct_sum.of_disjoint`).

Over `Nat²`, subtraction fails: let `C = {(x, y) | y ≤ x}` and `V` be the vertical axis. Their intersection is `(0, 0)` and every point decomposes, yet `(1, 1)` itself lies in `C`, giving both `(1, 0) + (0, 1)` and `(1, 1) + (0, 0)` ([counterexample proof](tests/consumer/src/decompositions.sp)). The library keeps these properties separate:

- `submodule.sum` witnesses a decomposition; `direct_sum.Direct` requires uniqueness of components without requiring every vector to split; adding universal decomposition yields `Complementary`.
- `span.concat` and `span.split` convert between expansions over two families and their concatenation (even with shared vectors). Linear independence of the concatenated family is equivalent to independence of each part plus a direct sum of their spans (`span.independent_parts` + `direct_sum.of_independent` forward; `direct_sum.independent` backward).
- `direct_sum.sum_basis` constructs a basis of the sum of two submodules (for example, `(2, 0)` and `(0, 1)` span `2ℤ × ℤ` without spanning `(1, 0)` in [the generator tests](tests/consumer/src/generators.sp)); when complementary, `direct_sum.basis` gives a basis of the whole semimodule. Both work over semirings; only comparing lengths with `dimension.direct_sum_size` requires a nontrivial commutative ring.

## Dimension Counting When Submodules Overlap

In `ℤ³`, the `xy`-plane and `xz`-plane sum to the whole space and intersect along the `x`-axis; adding their dimensions counts the `x`-axis twice, and [the two-plane test](tests/consumer/src/products.sp) proves `3 + 1 = 2 + 2` using `grassmann.formula`.

Over a nontrivial commutative ring, choose the theorem matching your witnesses:

- **Upper bound only:** If `P` and `Q` have `m` and `n` generators and every vector of an independent family splits into a combination from both, `grassmann.independent_le_sum` bounds its length by `n + m` without any bases or intersection basis, requiring only decidable index equality on the independent family ([`sum_bound`](tests/consumer/src/products.sp) proves `dim(P + Q) ≤ dim Q + dim P` without a basis of `P ∩ Q`).
- **Exact formula:** Given finite bases of `P`, `Q`, `P ∩ Q`, and `P + Q`, `grassmann.formula` proves `dim(P + Q) + dim(P ∩ Q) = dim Q + dim P` (where `dim` is basis size, without assuming fields, direct sums, or an ambient basis).

The proof restricts `(x, y) ↦ x + y` to `P × Q`:

- **Image is `P + Q`:** Each sum decomposition gives a concrete preimage (works over any semiring via `linear_map.copair`).
- **Kernel is `{(x, −x) | x ∈ P ∩ Q}`:** Additive inverses and closure of `Q` under negation suffice; from `(x, y)` in the kernel, keep `x ∈ P` and negate `y ∈ Q` along `x = −y` to get `x ∈ Q`.
- **Comparing two bases of `P × Q`:** `grassmann.adapted_basis` combines the kernel and lifted image bases via `rank_nullity.restricted_basis` (needing only a ring, not commutativity), while `direct_sum.product_basis` places the bases of `P` and `Q` on the two axes; `dimension.submodule_size_eq` compares their sizes using commutativity and `1 ≠ 0` (`finite.either_size` counts right-then-left, putting `Q` first on the right-hand side).

Across modules, `kernel_basis` preserves the intersection's indices, `image_basis` preserves the sum's indices and vectors, and `adapted_basis` uses index type `finite.either(meet.indices, total.indices)` ([`adapted_size`](tests/consumer/src/products.sp) measures its length via `finite.either_size`). For `P = Q = ℤ`, the intersection basis `1` gives `(1, −1)`, while the sum basis `1` can split as `1 + 0` or `0 + 1`; `adapted_right` guarantees the second adapted basis vector matches the chosen preimage pair, giving `(−3, 8)` coordinates `(−8, 5)` or `(−3, 5)`:

```spore
import coordinates;
import finite;
import grassmann;
import integer;
import ring;
import semimodule;
import span;
import submodule;

static m = semimodule.regular(ring.integers.base);
static p = submodule.whole(m);
static b = span.whole_basis(coordinates.regular(ring.integers.base));
static meet = span.transfer(b, submodule.inter(p, p), _ => _ => finite.pair((), ()), _ => _ => ());
static left = span.transfer(b, submodule.sum(p, p), submodule.le_sum_left(p, p), _ => _ => ());
static right = span.transfer(b, submodule.sum(p, p), submodule.le_sum_right(p, p), _ => _ => ());

fn sizes() -> (finite.size(left.indices.rows) + finite.size(meet.indices.rows) ~= finite.one + finite.one) {
    grassmann.formula(ring.integers, ring.int_comm, integer.one_ne_zero, m, p, p, b, b, meet, left)
}

fn check_coordinates(total: span.BasisOf[Unit, Int, ring.integers.base, m, submodule.sum(p, p)], x: Int) -> Bool {
    let a = grassmann.adapted_basis(ring.integers, m, p, p, meet, total);
    let e = a.express(finite.pair(-3, 8), finite.pair((), ()));
    if e.coeff(finite.left[Unit, Unit](())) == x { e.coeff(finite.right[Unit, Unit](())) == 5 } else { false }
}

fn test_overlap() -> Bool {
    if check_coordinates(left, -8) { check_coordinates(right, -3) } else { false }
}

fn main() -> Bool { test_overlap() }
```

Over the semiring `ℕ`, even with all four finite bases present, the formula can fail: the [shear map](tests/consumer/src/decompositions.sp) `(a, b) ↦ (a + b, b)` has an image with basis `(1, 0), (1, 1)` summing with the vertical axis to `ℕ²` with zero intersection, yielding `2 + 0 ≠ 1 + 2`.

## When Can You Reorder Operations?

List concatenation is associative, yet swapping `[false]` and `[true]` changes the result; integer addition allows reordering, provided multiplicities are preserved. Pick the interface matching what holds:

- **Partition without reordering:** `fold.append` requires only `monoid.Monoid`. Use `fold.extend` with singleton images, `extend_single`, and `unique` for existence and pointwise uniqueness of the induced homomorphism, and `fold.map` to push homomorphisms inside products.
- **Swap double folds:** `fold.exchange` adds commutativity. Either axis may be empty or contain duplicates, with no decidable index equality needed; `fold.rectangle` folds by row and `fold.rows` rewrites row products pointwise.
- **Permute by value:** Given commutativity, a full enumeration, and decidable equality on the index type, `reindex.same_counts` allows any two lists with matching value multiplicities. Complete enumerations hit each value once and apply directly via `reindex.product` or `reindex.sum` (or `product_iso` / `sum_iso` across isomorphic index types).

For example, build a reversed enumeration of `Bool` and prove each value appears once to reorder **any** natural-number weighting:

```spore
import equality;
import finite;
import reindex;

static backward = reindex.enumerate(equality.bits, [true, false], j =>
    match j { Bool.True {} => refl(finite.one), Bool.False {} => refl(finite.one) });

fn sum_order(weight: Bool -> Nat) -> (
    finite.sum(backward.rows, weight) ~= finite.sum(finite.bits.rows, weight)
) {
    reindex.sum(equality.bits, backward, finite.bits, weight)
}
```

The [standalone consumer app](tests/consumer/src/main.sp) also proves dot-product invariance (`vector.dot_reindex`) and invariance of a rectangular matrix's Frobenius squared norm under row and column isomorphisms (`matrix.reindex_sq`), preserving all coordinates without dropping rows or columns.

## Querying Bilingual Documentation

From the repository root, inspect signatures and bilingual documentation with `spore doc`:

```sh
mise exec -- spore doc --stdlib src -l en reindex.same_counts
mise exec -- spore doc --stdlib src -l zh-Hans reindex.same_counts
```

You can also inspect whole modules (`fold`) or fields (`measure.Choice.listed`).

## Development

```sh
mise install --locked
mise run check
mise run test
```

See the [contributing guide](CONTRIBUTING.md) and [MIT license](LICENSE).
