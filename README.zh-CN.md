# Spore Mathlib

[English](README.md) · **简体中文**

Spore 的通用数学库，提供代数结构、有限求和与求积、整数运算、向量和矩阵的可计算定义与证明。库本身没有平台依赖，已通过 Spore `0.0.1-alpha.6` 验证。

## 作为依赖使用

将本仓库放在应用目录旁，在应用的 `spore.toml` 中添加本地依赖：

```toml
[dependencies]
mathlib = { path = "../mathlib" }
```

按模块名导入。下面用一个只有一行的矩阵算两次平方和：直接对各格平方求和，或者把这一行和自己做点积。两种方法都应得到 13。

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

在仓库根目录运行 `mise exec -- spore test tests/consumer/spore.toml` 即可验证[完整应用](tests/consumer/src/main.sp)。其中 `test_row_norm` 检查这个例子，`row_bound` 则调用由类型检查器验证的通用定理 `matrix.column_bound`。

如果只选第二列，平方和变成 9。为什么必须证明选取不重复？把第二列选两次，结果就是 18，反而超过了原来的 13。[应用中的 `selected_bound`](tests/consumer/src/main.sp) 用 `finite.Embedding` 给出选取方式、识别所选位置的测试和单射证明，再调用 `matrix.restrict_cols`。

## 模块

| 模块 | 计算 | 证明 |
| --- | --- | --- |
| [monoid](src/monoid.sp) | 幺半群、同态、逆元和列表拼接 | `cancel_left`、`inverse_product`、`conjugate`、`map_commutator`、`map_div_eq_unit` |
| [int_add](src/int_add.sp) | 有符号整数加法群 | `induct` 从零向两侧归纳；`comm`、`assoc`、`inverse` 包括和跨过零的情形 |
| [power](src/power.sp) | 幺半群中的自然数次幂、群中的整数次幂 | `add`、`signed_add`、`map_signed`；`unique` 证明整数加法群同态由一的像决定 |
| [semiring](src/semiring.sp) | 半环、保幺同态、自然数半环 | `left`、`right` 将乘法变成加法同态；`square_add` 展开和的平方；`cast_unique` 证明自然数映射的唯一性 |
| [ring](src/ring.sp) | 环、减法、整数环 | `neg_mul_neg`、`map_sub`、`int_comm`；`cast_unique` 证明整数映射的唯一性 |
| [fields](src/fields.sp) | 带非零分母证明的除法、二元域、整数模二同态 | `div_unique`、`div_add_div`、`div_mul_div`、`map_div`、`injective` |
| [dual_number](src/dual_number.sp) | 对偶数的加法、乘法和平方为零的变量 ε | `comm`、`square_zero` |
| [nilpotent](src/nilpotent.sp) | 幂零元及其幂零指数见证 | `of_power`、`mul`、`add`、`sum`、`of_annihilator`、`one_eq_zero` |
| [equality](src/equality.sp) | 积、不交并和列表的相等判定，可沿同构搬运 | `diagonal` 证明自身必命中，`reflects` 将命中还原为等式；`member` 在完整枚举中定位下标 |
| [fold](src/fold.sp) | 按清单顺序求积、按行求积、从单元素的像构造同态 | `append`、`either`、`map`、`exchange`、`single`、`closed`、`erase_unit`；`prove_all` 和 `use_all` 按位置存取见证，`tabulate_at` 证明按下标查表取回选定的见证 |
| [reindex](src/reindex.sp) | 凭次数证明构造枚举，计算每个值的贡献 | `histogram`、`same_counts`、`product_iso`、`sum_iso`、`size_iso` |
| [finite](src/finite.sp) | 计数、自然数求和、积与不交并的枚举、同构换名和单射选取 | `product_size`、`either_size`、`sum_image`、`sum_pull`、`size_erase` |
| [measure](src/measure.sp) | 从非空清单里选出权重不高于平均值的项 | `Choice.listed`、`Choice.bound`、`sum_bound`、`zero_budget`、`sum_injective` |
| [selection](src/selection.sp) | 按布尔谓词累加系数 | `read_count` 允许重复；`read_back` 要求目标恰好命中一次 |
| [integer](src/integer.sp) | 有符号整数的奇偶性、绝对值、平方 | `add`、`product` 证明奇偶运算律，`one_ne_zero` 给出整数环的非平凡性，`square_zero` 从平方为零推出原数为零 |
| [integer_order](src/integer_order.sp) | 有符号整数的比较、平移、加减与平方 | `subtract_bound` 对减数反向比较，`square_bound` 证明非负整数的平方保持次序 |
| [halving](src/halving.sp) | 整数加倍、向零取整的减半 | `restore` 还原偶数，`descend` 证明能反复精确减半的整数只能为零 |
| [semimodule](src/semimodule.sp) | 左半模、积半模、有限线性组合 | `combine_zero_of_mem`、`combine_either`、`combine_cons`、`combine_congr`、`combine_coeff_congr`、`combine_single`、`combine_add`、`scale_combine`；在环上由负一的作用构造向量的加法逆元 |
| [linear_map](src/linear_map.sp) | 线性映射的复合、逐点运算、投影与余配对 | `map_combine`、`unique`、`copair`、`copair_unique`、`addition`、`antidiagonal`。`scale` 只要求给定标量与其他标量可交换 |
| [submodule](src/submodule.sp) | 子半模、交、和、直积、核、带原像见证的像 | `le_inter`、`sum_le`、`sum_mono`、`product`、`sum_le_image_add`、`image_add_le_sum`、`image_le`、`le_preimage`、`range_le_kernel`、`injective_of_kernel` |
| [span](src/span.sp) | 张成子模、展开系数、子模的有限基 `BasisOf` | `le`、`concat`、`split`、`generated_basis`、`ext`、`map_spans`、`map_independent`、`independent_of_zero`、`basis`、`pull_coord`、`transfer`、`transfer_member`、`image_basis` |
| [coordinates](src/coordinates.sp) | 对偶族、有限基、按基向量的像延拓线性映射 | `recover`、`independent`、`lift_dual`、`extend_at`、`extend_unique`、`ext` |
| [bilinear](src/bilinear.sp) | 双线性映射、二元点积、二阶行列式 | `fix_left`、`fix_right` 给出线性映射；`alternate_self` 证明交替映射在对角线上为零；`det_pair_apply` 给出二阶行列式的计算公式 |
| [matmul](src/matmul.sp) | 半环上矩形矩阵的加法、乘法、行向量右乘和迹 | `assoc`、`identity_mul`、`mul_identity`、`map_mul`、`TrivialLeftKernel`、`trace_mul` |
| [representation](src/representation.sp) | 线性映射的矩阵表示、从矩阵重建映射、换基 | `matrix_realize`、`realize_matrix`、`compose`、`change_inverse`、`trace_eq`、`size_eq` |
| [elimination](src/elimination.sp) | 不做除法的行消元 | `clear_at` 证明指定元素变为零，`clear_combine` 和 `clear_mul` 说明删去该位置后向量和矩阵乘积的变化 |
| [dimension](src/dimension.sp) | 线性无关族与生成元数、矩阵分解、有限基等长 | `independent_le_generators`、`row_factor_bound`、`basis_size_eq`、`injective_bound`、`surjective_bound`、`submodule_le`、`submodule_size_eq`、`direct_sum_size` |
| [projection](src/projection.sp) | 用像的有限基构造线性提升、代表投影和核投影 | `map_lift`、`lift_unique`、`lift_at`、`idempotent`、`in_kernel`、`kernel_fixes`、`decompose_unique`、`preimages_basis` |
| [direct_sum](src/direct_sum.sp) | 子模的内直和、互补投影、直和基与直积基 | `disjoint`、`of_disjoint`、`project_unique`、`of_idempotent`、`of_image_basis`、`sum_basis`、`product_independent`、`product_basis` |
| [rank_nullity](src/rank_nullity.sp) | 从核和像的基构造源模或子模的基 | `basis`、`restricted_basis` 构造基；`formula`、`restricted_formula` 证明秩–零化度公式 |
| [grassmann](src/grassmann.sp) | 子模和中的独立族上界、适配基与格拉斯曼维数公式 | `independent_le_sum`、`kernel_basis`、`image_basis`、`adapted_basis`、`adapted_left`、`adapted_right`、`formula` |
| [vector](src/vector.sp) | 整数点积 | `parity` 给出点积最低位，`halve` 处理一侧系数全偶的情形 |
| [matrix](src/matrix.sp) | 矩形整数矩阵的列平方和、总平方和及零列数 | `column_bound` 限制非零列数，`one_per_column` 计算每列恰有一个 1 的指示矩阵平方和 |

## 分块与选取

- `finite.pairs(xs, ys)` 按 `xs` 的顺序为每一项遍历 `ys`，两边的重复项都保留。`measure.sum_pairs` 把积清单的和写成二重和，`measure.exchange` 交换求和顺序。内层的 `finite.subtotal` 与 `finite.sum` 归约到同一表达式，因此[应用中的 `sum_by_column`](tests/consumer/src/main.sp) 可以直接用两层 `finite.sum` 写出结论。
- `matrix.transpose_sq` 证明转置保持平方和。`row_blocks` 和 `col_blocks` 分别按行、列的第一个下标分块，所有块的平方和加起来等于原值。
- `matrix.restrict_rows` 和 `restrict_cols` 证明单射选取不会增加平方和。选取的一轴用 `Enumeration`，另一轴可以是带重复项的列表。`pad_rows` 给每行配一组副下标，若每组只有一个位置保留原行，其余位置补零，则平方和不变。

## 使用边界

- `pub` 导出名称，`open` 允许跨模块证明展开定义。例如 `finite.sum` 和 `selection.mix` 可直接展开。`integer.odd` 和 `halving.half` 的实现不对外展开；[消费示例](tests/consumer/src/main.sp)中的 `restore_negated_double` 用 `integer.opposite` 和 `integer.double` 证明偶数取反仍是偶数，再调用 `halving.restore`。
- `List` 可以重复，求和与点积按出现次数计算。`Enumeration.once` 要求每个能单独识别目标的谓词恰好命中一次，并不假定所有类型都能判定相等。
- 由 `a ≤ b ≤ c` 可得 `(b − a)² ≤ (c − a)²`。[跨包证明](tests/consumer/src/main.sp)中的 `squared_span` 先证明 `0 ≤ b − a`，再比较差和平方。不能直接对有符号数两边平方，例如 `−3 ≤ 1`，但 `9 > 1`。
- `measure.below_average(fallback, xs, weight)` 只在空表时使用备用值。非空时，`listed` 证明清单可以在所选项处拆开；`bound` 证明所选权重乘以清单长度不超过权重总和。
- `matrix.frobenius_sq` 返回每格平方之和，不开平方根。行列下标可以是不同类型；传入重复行或列会重复计数。目前不提供一般域上的矩阵秩或实数范数。

## 一条证明能换几种数？

把自然数 3 代入多项式，得到 3² + 3 + 1 = 13。先把 3 化成模二的 1 再代入，得到 1。两个结果模二相同，原因是约化同时保持加法、乘法和一。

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

[独立应用中的 `map_quadratic`](tests/consumer/src/algebra.sp) 对**任意**保幺半环同态和输入证明了这个等式。选接口时注意：

- `power.pow` 只要求幺半群。允许负指数的 `power.signed` 还需要逆元。在加法群中，幂表示倍数；[整数乘法](src/ring.sp)的结合律由同态保持整数倍推出。
- `semiring.Semiring` 不要求乘法可交换。要展开两个元素乘积的幂，给出这两个元素可交换的证明即可。对 `semiring.Hom` 使用 `additive` 或 `multiplicative`，即可复用 `fold.map` 和 `power.map`。
- `semiring.cast` 和 `ring.cast` 是唯一的保幺同态，但不一定是单射：在二元域中，二和零的像相同。`fields.injective` 要求**源**是相等性可判定的域，**目标**是零与一不同的半环。整数到二元域不符合这个前提。

对照 Rattle/AnTT 的 [Start](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/examples/src/Start.antt)、[Algebra](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/examples/src/Algebra.antt) 和 [Arithmetic](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/examples/src/Arithmetic.antt)，可在独立应用中找到以下证明：

- `conj_mul` 和 `comm_of_sq`：共轭保持乘法；若每个元素的平方都是单位元，则乘法可交换。
- `commutator_mem_ker` 和 `map_quadratic`：交换子经同态映入交换幺半群后是单位元；保幺半环同态保持上面的二次式。
- `nat_ring` 和 `cast_down`：展开自然数之和的平方；将自然数表达式 `m * n + 1` 映入任意半环。`odd_next` 和 `nat_linear` 用奇偶位证明奇数的后继为偶数、满足 `a + 2 * b = 7` 的自然数 `a` 必为奇数。

这些证明不导入外部证明项。这里用半环而非具体实数来表述 `cast_down`，用布尔值而非余数来表述奇偶性；没有构造实数，也没有证明两套系统的定义等价。

## 两个向量的像能确定整个映射吗？

设一个整数平面上的线性映射把 (1, 0) 送到 (1, 0)，把 (0, 1) 送到 (3, 1)。因为 (2, −3) 是第一个基向量的两倍减去第二个的三倍，它的像只能是 (2, 0) − (9, 3) = (−7, −3)。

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

这里有两个不同的问题：

- **能否构造？** `coordinates.Dual` 给出一族向量和能逐一识别它们的线性坐标映射。`recover` 证明能从线性组合读回任意系数。`extend` 用这些坐标构造映射，`extend_at` 证明每个给定向量都被送到指定的像。
- **是否唯一？** 只规定 (1, 0) 的像时，恒等映射和向第一轴的投影都满足要求，但对 (3, 4) 的结果不同。`Basis.expand` 额外保证整空间里的每个向量都能由这些坐标重建，`extend_unique` 才能推出延拓逐点唯一。

[独立应用](tests/consumer/src/operators.sp)将同一个剪切映射写成投影与乘法的组合。`shear_from_columns` 证明两种写法对任意半环、任意参数和输入都一致；在不要求交换律的半环中，第二个坐标在**右侧**乘参数。`shear_kernel` 证明核只有零向量，`shear_injective` 在环上用核判据推出单射。

同一应用还对照上面的 Algebra 示例，检查线性映射复合、算子相减、双线性展开和剪切矩阵的二阶行列式。这里没有假设所有半模都有基，也没有定义一般维数或任意阶行列式。

## 能表示所有向量，就能当作基吗？

2 和 3 能生成每个整数：3 − 2 = 1，把等式两边乘以 x 即可。但 1 也等于 2 × 2 − 3，同一个数有两组不同的系数。所以它们**张成**整数，却不是一组基。

`span.generated` 把“属于张成子模”表示成一组系数和一条等式。下面先拼出 1，再用数乘得到任意整数的表示。例如 −7 = 7 × 2 − 7 × 3：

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

要从向量族构造基，给出下标的相等判定、`span.Spans` 和 `span.Independent`，再调用 `span.basis`。前者为每个向量选一组系数，后者证明相等的线性组合必有逐项相等的系数。为什么不必另外证明坐标读取是线性的？把两个向量的系数逐项相加，就得到了向量之和的一种表示。由唯一性，这正是为向量之和选出的坐标。零和数乘也一样。

[独立应用](tests/consumer/src/generators.sp)用 (1, 1) 和 (0, 1) 构造了一组基。`test_diagonal` 读出 (−3, 5) 的坐标 (−3, 8)，再用 `coordinates.synthesize` 重建原向量。另两个例子说明了前提为什么不能省：

- **只检查零组合够吗？** 在环上可以用 `span.independent_of_zero`，因为能把两组系数相减。在自然数半环上，两个生成元都取 1，只有 (0, 0) 能表示零，但 (1, 0) 和 (0, 1) 都能表示一。`trivial_naturals` 和 `not_independent` 分别证明这两件事。
- **线性无关就有对偶族吗？** 整数中的单个生成元 2 线性无关，但任何整数线性映射都把 2 送到某个偶数，不可能读出 1。这就是 `independent_two` 和 `no_reader` 的区别。即使不能读出坐标，`span.ext` 仍能从两个线性映射在生成元上相等，推出它们在张成子模上相等。

## 换一组基，矩阵里的哪些数会变？

沿用上面的剪切，把平面的基换成 (1, 0) 和 (3, 1)。同一个向量 (2, −3) 在新基下的坐标是 (11, −3)，因为 11 × (1, 0) − 3 × (3, 1) = (2, −3)。

`representation.matrix` 把每个源基向量的像写成**一行**，输入坐标从左边乘矩阵。上面的剪切矩阵因此是两行 (1, 0)、(3, 1)。即使标量乘法不交换，先做 `f` 再做 `g`，也能按这个顺序把两个矩阵相乘。换基只是在两组坐标下表示恒等映射。

再看映射 (x, y) ↦ (2x, x)。在标准基下，两个基向量的像是 (2, 1) 和 (0, 0)。在新基下，第一个像的坐标是 (−1, 1)，第二个像 (6, 3) 的坐标是 (−3, 3)。对角元从 2、0 变成 −1、3，和却同为 2。这个和叫作**迹**。

为什么迹不变？如果矩形矩阵 A 和 B 正反都能相乘，A·B 和 B·A 的迹就分别是所有 Aᵢⱼ Bⱼᵢ 和 Bⱼᵢ Aᵢⱼ 的和。只要每对相乘的元素能交换，这两个和就相等，哪怕两个方阵大小不同：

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

让 A 把旧坐标换成新坐标，让 B 接受新坐标，做完线性映射后输出旧坐标。A·B 和 B·A 就分别是同一映射在旧基和新基下的矩阵。`representation.trace_eq` 用这个办法证明了交换半环上的换基不变性，不必先假设两组基一样大。

对恒等映射，迹是把每个基向量贡献的一相加。[独立应用](tests/consumer/src/matrices.sp)中的 `plane_size` 因而能证明整数平面的任意有限基都恰有两个向量。这里用到了自然数到整数的映射是单射。在二元域中，二和零的像相同：`test_characteristic_two` 检查二维平面的恒等映射的迹是零。此时单靠迹不能确定基的大小。

## 迹读不出维数时怎么办？

在二元域里，二维平面的恒等映射和零维空间的恒等映射都有迹零。为什么平面的基仍然只能有两个向量？

假设有一组基只有一个向量。把标准坐标换成这组坐标再换回来，就能先把两个数压成一个数，再**线性地**还原两个数。这要求一个两行一列的矩阵乘一个一行两列的矩阵，乘积是二阶单位矩阵。`dimension.identity_bound` 排除了这种分解。交换两组基的角色，也排除了多于两个向量的基。

[独立应用](tests/consumer/src/dimensions.sp)中的证明接收任意一组基，不枚举所有可能的基：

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

[无除法消元](src/elimination.sp)还适用于有零因子的环。设 A·B = w·I，内层位置比行数少。若系数行 c 满足 c·(A·B) = 0，逐列读这个等式就得到每个 cᵢ·w 都为零。下面的通用证明说明，这样的 w 一定是**幂零元**，即某次幂为零。若 w 是一，就只能有一等于零。

“幂零”不能换成“等于零”。`test_short_factorization` 将两次[对偶数](src/dual_number.sp)构造叠在一起，得到 x² = y² = 0 而 xy ≠ 0 的两个元素。列 (x, y) 乘行 (y, x) 恰好得到对角元为 xy 的二阶标量矩阵。测试用证明返回的指数验证了 xy 的相应次幂为零。

- 手里的清单不是基？只要能用它表示对偶族的每个向量，`dimension.dual_le_generators` 就给出清单长度的下界。独立应用中的 `generator_bound` 用它证明：二元域上的对偶数环有零因子，但它的平面仍至少需要两个生成元。
- 只比较对偶族和基的大小，用 `dimension.dual_le_basis`。前者无需张成；仅有线性无关性并不能直接当作对偶族使用。
- 比较线性映射两端的大小时，`coordinates.lift_dual` 能把目标中的对偶族搬到选定的原像上。只需这些向量有原像，`dimension.dual_le_range_generators` 就能限制对偶族的大小。若映射是满射，`dimension.surjective_bound` 证明目标的基不比源的基大，选取原像的函数无需线性。
- 已有两组有限基时，非平凡交换环用 `dimension.basis_size_eq`，包括正特征和有零因子的情形。不要求标量可判等。
- 若标量只是交换半环，但自然数映入其中是单射，仍可用 `representation.size_eq`。这些结论都不假设每个模有基，也不负责寻找基。

## 没有坐标读取函数，怎么限制独立向量的个数？

整数平面里的 (2, 0) 和 (0, 2) 线性无关：若 2x = 2y = 0，则 x = y = 0。但不能用整数线性映射从 (2, 0) 读出 1。能否把这两行都写成某一个向量的整数倍？

假如能，那就相当于把矩阵分解成一列乘一行。比如把 (7, −4) 分别乘以 2 和 3，得到 (14, −8) 和 (21, −12)。第一行乘以 −3，第二行乘以 2，相加恰好是零。下面的 `one_slot` 不依赖这几个数，甚至不限制输出有多少列：只要两行都通过同一个位置展开，就不可能只有平凡的零组合。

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

[独立应用的 `doubled_bound`](tests/consumer/src/generators.sp)把这个结论用在任意有限阶的 2·I 上。它先证明行向量乘 2·I 只会逐项加倍，再用整数加倍的单射性证明左核平凡。于是任何分解都至少需要与行数一样多的内层位置。

一般证明为什么能绕过除法？设一组向量都由同一份较短的清单展开，且每个零组合的每个系数乘以 q 都是零。我们证明 q 幂零。

1. 在第一行展开式里任选一个系数 p。其余每行乘以 p，再减去第一行的适当倍数，消去这一列。新行之间的零组合可以还原为原来的零组合，其中各尾项的系数都多乘了 p。因此对更小的问题，p·q 满足原来的条件。归纳可知每个 p·q 都幂零。
2. 取任意 z，假设它乘以所有这些 p·q 都得零。于是 z·q 乘以第一行向量也得零。这本身就是一个零组合，故 z·q² = 0。清单为空时同样成立，因为第一行已经是零向量。
3. [公共零化子引理](src/nilpotent.sp)说明：有限个幂零元的所有公共零化子若都被某个数乘成零，这个数也幂零。用在上一步得到 q² 幂零，因而 q 幂零。

对线性无关族可以取 q = 1。非平凡环中 1 的任何次幂都不为零，较短的清单因此不可能存在。使用时按已有的证据选接口：

- **向量**：`dimension.independent_le_generators` 只需要这组向量各自的展开，不要求清单张成整个模。若已有一组基，可用 `dimension.independent_le_basis`。两者都只需判定独立族的下标是否相等。
- **线性映射**：`dimension.injective_bound` 证明单射不降低有限基的长度，不要求线性左逆。`dimension.independent_le_range_generators` 只需要给目标独立族逐个找原像，就能用源模的生成元数限制它的大小。
- **矩阵**：`dimension.row_bound` 证明独立的行不多于列；`dimension.row_factor_bound` 则限制分解的内层长度。两者都要求 `matmul.TrivialLeftKernel`。仅有非零行不够：[ε 组成的一阶矩阵](tests/consumer/src/dimensions.sp)非零，但 ε² = 0。

这些大小界适用于非平凡交换环，不要求标量可判等。它们不负责求出一组极大独立行，也不返回矩阵的秩。

### 选几行、几列能还原整张矩阵？

设选出的两行在两列上恰好是 (1, 0) 和 (0, 1)。如果某行是这两行的线性组合，在那两列读到 (7, 5)，那么它的系数就是 7 和 5。若每行都能这样展开，把选出的列排成左矩阵，选出的行排成右矩阵，二者相乘就得到原矩阵。

[`skeleton.recover` 和 `skeleton.reconstruct`](src/skeleton.sp) 对任意有限阶的单位子矩阵证明这两步，只要求半环。张成条件不可省略，例如二阶单位阵的左上角虽然是 1，第一行却无法表示第二行。

在非平凡交换环上，`skeleton.factor_bound` 将任意分解限制到单位子矩阵，证明内层长度至少等于它的阶数。这一步无需张成条件。[独立应用](tests/consumer/src/sampling.sp)允许用任意整数标行，证明两列乘两行可以还原每个条目，并且一个内层位置不够。

## 核和像怎样拼出一组基？

把整数平面上的点 (x, y) 投影到 y。知道结果是 5，就能还原原来的点吗？不能。(0, 5) 和 (15, 5) 都投影到 5，它们的差在水平轴上。所有投影到零的向量组成**核**，在这里就是水平轴，基向量取 (1, 0)。

投影的**像**是全体整数，基向量取 1。给 1 选一个原像，不妨选 (3, 1)。要表示 (−2, 5)，先用 5 倍的 (3, 1) 匹配它的投影，剩下 (−17, 0) 正好在核里。于是

> (−2, 5) = −17 × (1, 0) + 5 × (3, 1)。

系数为什么唯一？把等式投影回去，第二个系数只能是 5。减掉这一项，核里的坐标也就确定了。下面让 `rank_nullity.basis` 从两组基构造平面的基，再读出这两个系数。两侧都只有一个下标，所以用 `Either` 的标签区分来源。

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

这里用 `y ↦ (3, y)` 给出原像。它甚至不把零送到零，但我们只需要为每个像基向量选一个原像，不需要线性截面。

[独立应用](tests/consumer/src/generators.sp)把映射改成 (x, y) ↦ 2x。像是偶数子模，基向量是 2。−6 可以由 (−3, 4) 或 (−3, 9) 得到，`test_two_preimages` 检查两份见证都给出坐标 −3。这个坐标读取函数无法线性延拓到所有整数，因而 `span.BasisOf` 只要求对**带成员见证的向量**给出展开。

- **构造基**：给出核与像的有限基，`rank_nullity.basis_of_inverses` 只要求源向量有加法逆元。在环上，`rank_nullity.basis` 用负一数乘构造逆元。若只考虑源模的子模 P，用 `restricted_basis`；此时的核是 P 与原核的交，`submodule.inter` 同时保留“属于 P”和“映到零”两份见证，像也只取 P 中向量的像。
- **比较长度**：在非平凡交换环上，`dimension.submodule_le` 证明包含关系给出基长度的上界，`submodule_size_eq` 因而能比较同一子模的两组基，无需环境模有基。将刚拼出的基和给定的源基比较，就得到**秩 + 零化度 = 源基长度**，即 `rank_nullity.formula`。限制到 P 时用 `rank_nullity.restricted_formula`。

一般环上的子模未必有基，所以不能从源模有有限基直接推出核和像也有有限基。这两个公式都要求明确给出所用的三组基。

## 不知道核的基，能分出核分量吗？

仍看投影 f(x, y) = y。若直接用上面的 (3, y) 作为代表，零的代表就是 (3, 0)，这样的选法不可能是线性的。改为只保留基向量 1 的原像 (3, 1)，再按坐标做线性组合，5 的代表就变成了 5 × (3, 1) = (15, 5)。

`projection.representative` 把 (−2, 5) 送到这个代表，`projection.kernel` 给出差 (−17, 0)。这次不必知道水平轴的基，甚至不必知道核是否有基。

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

为什么这两个分量唯一？假设 x = u + v，其中 u 在核中，v 是选定原像的线性组合。施加 f 后只剩 f(v)，它在像基下的坐标唯一。这些系数确定 v，减掉 v 就确定了 u。这正是 `projection.decompose_unique` 的两个结论。**唯一性只针对选定的张成子模**。若把 1 的原像换成 (0, 1)，同一个点就会拆成 (−2, 0) 和 (0, 5)。

更一般地，给定线性映射 f、源子模 P 和 f(P) 的有限基，只要为线性映射 g 的每个值给出来自 P 的原像，`projection.lift` 就能构造取值于 P 的线性映射 L，使 f(L(x)) = g(x)。这里有两条容易混淆的保证：

- 固定像基及其选定原像，逐点给出的见证可以不同。`projection.lift_eq` 保证 g 的值相等时，L 的值也相等。
- 当 g 的值是像基向量时，`projection.lift_at` 保证取回基中选定的原像。若这组基由 `span.transfer` 搬运而来，`span.transfer_member` 还保证它正是正向包含关系给出的那一份见证中的原像。

提升和取代表只要求半环。做减法才需要源向量有加法逆元，不要求目标也有逆元。

## 交为零，分解就唯一吗？

在整数平面中，把 (−2, 5) 写成一个水平向量和一个对角线向量的和。第二坐标只能来自对角线，所以对角线分量是 (5, 5)，剩下的水平分量是 (−7, 0)。这个算法就是先算 h(x, y) = (y, y)，再取原向量与 h 的差。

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

这里 h 满足 h(h(x)) = h(x)。只要向量有加法逆元，`of_idempotent` 就能用这个等式把每个向量拆成核分量与像分量，不需要基。`project` 取右分量，交换两个子模后就能取左分量。

更一般地，在环上，如果两份分解的和相等，那么两个左分量的差也等于两个右分量按相反顺序相减的差。这个差同时属于两个子模，若交为零，分量就相等。这是 `direct_sum.of_disjoint`。

在自然数平面中，这个推理会卡在减法。令 C 为所有满足 y ≤ x 的点组成的子模，V 是竖直轴。它们的交只有原点，每个点也都能沿坐标轴分解。但 (1, 1) 自己就在 C 中，于是有两种分解：

- (1, 0) + (0, 1)
- (1, 1) + (0, 0)

[反例的完整证明](tests/consumer/src/decompositions.sp)同时给出零交、处处可分解和分量不唯一的证据。库把这几个条件分开：

- `submodule.sum` 的成员见证给出一份实际分解。`direct_sum.Direct` 只要求分量唯一，不要求所有向量都能分解。再给出每个向量的分解，才是 `Complementary`。
- `span.concat` 和 `span.split` 在两份展开和拼接族的展开之间转换，即使两侧有相同的向量也能用。拼接族线性无关，等价于两侧各自线性无关，且两侧的张成子模构成直和。正向用 `span.independent_parts` 和 `direct_sum.of_independent`，反向用 `direct_sum.independent`。
- `direct_sum.sum_basis` 给出两个子模之和的基。例如，[(2, 0) 和 (0, 1)](tests/consumer/src/generators.sp) 是 2ℤ × ℤ 的基，却不能表示 (1, 0)。两个子模互补时，用 `direct_sum.basis` 得到整个半模的基。这两个构造都适用于半环；用 `dimension.direct_sum_size` 与另一组基比较长度，才要求非平凡交换环。

## 两个子模有重叠时，维数怎么算？

在 ℤ³ 中，xy 平面与 xz 平面的和是整个空间，交是 x 轴。把两个平面的维数相加，x 轴就算了两遍。[这两个平面的例子](tests/consumer/src/products.sp)用 `grassmann.formula` 证明了 3 + 1 = 2 + 2。

在非平凡交换环上，可以按手头的证据选择结论。

- **只求上界**。P 和 Q 分别由 m 个和 n 个向量生成。只要能把线性无关族的每个向量分解成这两边的线性组合，`grassmann.independent_le_sum` 就给出长度上界 n + m。生成族可以有重复，无须给出任何基，只需能判定独立族的下标是否相等。[跨包例子](tests/consumer/src/products.sp)中的 `sum_bound` 用它从 P、Q 和 P + Q 的基推出 dim(P + Q) ≤ dim Q + dim P，全程不需要交的基。
- **求精确等式**。给出 P、Q、P ∩ Q 和 P + Q 的四组有限基，`grassmann.formula` 证明

> dim(P + Q) + dim(P ∩ Q) = dim Q + dim P。

这里的维数指基的长度。无需标量构成域、和为直和或环境模有基。一般环上的子模未必有基。

证明的关键是把加法映射 (x, y) ↦ x + y 限制到 P × Q。

- **像是 P + Q**。和中的每份分解都给出一个具体原像。直积、余配对 `linear_map.copair` 和像的这段证明都适用于半环。
- **核由 (x, −x) 组成**，其中 x 属于 P ∩ Q。向量有加法逆元且 Q 对取负封闭就够了。给定核中的 (x, y)，保留 x 在 P 中的见证。把 y 在 Q 中的见证取负，再沿 x = −y 运输，就得到了 x 在 Q 中的见证。
- **比较同一个直积的两组基**。`grassmann.adapted_basis` 用 `rank_nullity.restricted_basis` 拼起核基与像基的原像。只需环以及交与和的基，乘法不必交换。`direct_sum.product_basis` 则把 P 和 Q 的基分别放在两条轴上。最后用 `dimension.submodule_size_eq` 比较长度，这一步才用到乘法交换律和 1 ≠ 0。`finite.either_size` 按右、左顺序计数，所以等式右边先写 Q。

跨包使用时，`kernel_basis` 保留交的下标，`image_basis` 保留和的下标和基向量。`adapted_basis` 的下标是 `finite.either(meet.indices, total.indices)`。[独立应用](tests/consumer/src/products.sp)里的 `adapted_size` 直接用 `finite.either_size` 计算长度。

取 P = Q = ℤ。交的基向量 1 给出 (1, −1)。和的基向量 1 可以拆成 1 + 0 或 0 + 1，`adapted_right` 保证第二个基向量就是选定的那对分量。同一个 (−3, 8) 因而有两种坐标。

| 1 的分解 | 第二个基向量 | (−3, 8) 的坐标 |
| --- | --- | --- |
| 1 + 0 | (1, 0) | (−8, 5) |
| 0 + 1 | (0, 1) | (−3, 5) |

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

在半环 ℕ 上，即使四组基都已给出，公式也可能失效。[剪切映射](tests/consumer/src/decompositions.sp) (a, b) ↦ (a + b, b) 的像有两个基向量 (1, 0) 和 (1, 1)。它与竖直轴的和是整个平面，交只有零，等式两边分别为 2 + 0 和 1 + 2。

## 什么时候能换顺序？

列表拼接满足结合律，但拼接 `[false]` 和 `[true]` 时交换顺序会改变结果。整数加法允许换序，但也不能丢掉重复项。根据手里的证据选接口：

- **只分段，不换序**：`fold.append` 只需要 `monoid.Monoid`。用 `fold.extend` 指定单元素的像，`extend_single` 和 `unique` 证明拼接同态存在且逐点唯一。用 `fold.map` 把同态移进求积。
- **交换两重求积**：`fold.exchange` 另要交换律。两轴都可为空或有重复，不要求判定下标相等。用 `fold.rectangle` 先按行求积，再合并各行；`fold.rows` 允许用逐行等式替换每一行的积。
- **按值重排**：在交换律的基础上，给出有限类型的完整枚举和相等判定后，`reindex.same_counts` 允许任意两份清单，只要求逐值出现次数相同。完整枚举的每个值恰好出现一次，直接用 `reindex.product` 或 `reindex.sum`。两端类型不同时用 `product_iso` 或 `sum_iso`。

例如，下面独立构造一份反向枚举。构造者只需证明两个布尔值各出现一次，随后就能对**任意**自然数权重换序：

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

[独立应用](tests/consumer/src/main.sp)还用 `vector.dot_reindex` 证明点积不依赖枚举顺序，用 `matrix.reindex_sq` 证明行列分别沿同构换名后，矩形矩阵的平方和不变。它们保留所有坐标，不是删去某些行或列。

## 查询双语文档

在仓库根目录用 `spore doc` 按限定名查询签名和说明。例如，比较两份列表的积时，`reindex.same_counts` 要求每个值的出现次数相同，仅有列表长度相同并不够。

```sh
mise exec -- spore doc --stdlib src -l en reindex.same_counts
mise exec -- spore doc --stdlib src -l zh-Hans reindex.same_counts
```

同样可以查询模块（如 `fold`）或字段（如 `measure.Choice.listed`）。

## 开发

```sh
mise install --locked
mise run check
mise run test
```

参见[贡献指南](CONTRIBUTING.md)和 [MIT 许可证](LICENSE)。
