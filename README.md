# Spore Mathlib

Spore 的通用数学库，提供代数结构、有限求和与求积、整数运算、向量和矩阵的可计算定义与证明。库本身没有平台依赖，需要 Spore `0.0.1-alpha.3` 或更高版本。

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

## 模块

| 模块 | 计算 | 证明 |
| --- | --- | --- |
| [monoid](src/monoid.sp) | 幺半群、同态、逆元和列表拼接 | `interchange`、`cancel_left`、`right_inverse`、`map_inverse` |
| [int_add](src/int_add.sp) | 有符号整数加法群 | `comm`、`assoc`、`inverse`，包括和跨过零的情形 |
| [equality](src/equality.sp) | 带证明的相等判定，可沿同构搬运或组合为积、列表的判定 | `diagonal` 证明自身必命中，`reflects` 将命中还原为等式 |
| [fold](src/fold.sp) | 按清单顺序求积、按行求积、从单元素的像构造同态 | `append`、`map`、`unique`、`exchange`、`single` |
| [reindex](src/reindex.sp) | 凭次数证明构造枚举，计算每个值的贡献 | `histogram`、`same_counts`、`product_iso`、`sum_iso`、`size_iso` |
| [finite](src/finite.sp) | 计数、自然数求和、积枚举和同构换名 | `product_size`、`sum_image`、`sum_pull` |
| [measure](src/measure.sp) | 从非空清单里选出权重不高于平均值的项 | `Choice.listed`、`Choice.bound`、`sum_bound`、`zero_budget` |
| [selection](src/selection.sp) | 按布尔谓词累加系数 | `read_count` 允许重复；`read_back` 要求目标恰好命中一次 |
| [integer](src/integer.sp) | 有符号整数的奇偶性、绝对值、平方 | `add`、`product` 证明奇偶运算律，`square_zero` 从平方为零推出原数为零 |
| [integer_order](src/integer_order.sp) | 有符号整数的比较、平移、加减与平方 | `subtract_bound` 对减数反向比较，`square_bound` 证明非负整数的平方保持次序 |
| [halving](src/halving.sp) | 整数加倍、向零取整的减半 | `restore` 还原偶数，`descend` 证明能反复精确减半的整数只能为零 |
| [vector](src/vector.sp) | 整数点积 | `parity` 给出点积最低位，`halve` 处理一侧系数全偶的情形 |
| [matrix](src/matrix.sp) | 矩形整数矩阵的列平方和、总平方和及零列数 | `column_bound` 限制非零列数，`one_per_column` 计算每列恰有一个 1 的指示矩阵平方和 |

## 使用边界

- 跨模块证明可以展开标有 `open` 的定义，如 `finite.sum` 和 `selection.mix`。整数奇偶性和减半的实现保持封装。[消费示例](tests/consumer/src/main.sp)中的 `restore_negated_double` 用 `integer.opposite` 和 `integer.double` 证明偶数取反后仍为偶数，再调用 `halving.restore`。
- `List` 可以重复，求和与点积按出现次数计算。`Enumeration.once` 要求每个能单独识别目标的谓词恰好命中一次，并不假定所有类型都能判定相等。
- 由 `a ≤ b ≤ c` 可得 `(b − a)² ≤ (c − a)²`。[跨包证明](tests/consumer/src/main.sp)中的 `squared_span` 先证明 `0 ≤ b − a`，再比较差和平方。不能直接对有符号数两边平方，例如 `−3 ≤ 1`，但 `9 > 1`。
- `measure.below_average(fallback, xs, weight)` 只在空表时使用备用值。非空时，`listed` 证明清单可以在所选项处拆开；`bound` 证明所选权重乘以清单长度不超过权重总和。
- `matrix.frobenius_sq` 返回每格平方之和，不开平方根。行列下标可以是不同类型；传入重复行或列会重复计数。目前不提供一般域上的矩阵秩或实数范数。

## 什么时候能换顺序？

列表拼接满足结合律，但拼接 `[false]` 和 `[true]` 时交换顺序会改变结果。整数加法允许换序，但也不能丢掉重复项。根据手里的证据选接口：

- **只分段，不换序**：`fold.append` 只需要 `monoid.Monoid`。用 `fold.extend` 指定单元素的像，`extend_single` 和 `unique` 证明拼接同态存在且逐点唯一。用 `fold.map` 把同态移进求积。
- **交换两重求积**：`fold.exchange` 另要交换律。两轴都可为空或有重复，不要求判定下标相等。用 `fold.rectangle` 表示二重积。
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
