# Spore Mathlib

Spore 的通用数学库，提供有限求和、整数运算、向量和矩阵的可计算定义与证明。库本身没有平台依赖，需要 Spore `0.0.1-alpha.3` 或更高版本。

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

## 开发

```sh
mise install --locked
mise run check
mise run test
```

参见[贡献指南](CONTRIBUTING.md)和 [MIT 许可证](LICENSE)。
