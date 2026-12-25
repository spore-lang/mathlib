# Spore Mathlib

Spore 的通用数学库，提供可计算的定义和由类型检查器验证的证明。

## 作为依赖使用

将本仓库放在应用目录旁，在应用的 `spore.toml` 中添加本地依赖：

```toml
[dependencies]
mathlib = { path = "../mathlib" }
```

在应用的源码中按模块名导入。例如，两个布尔值组成的有序对共有四种：

```spore
import finite;

fn test_bool_pairs() -> Bool {
    let pairs = finite.product(finite.bits, finite.bits);
    List.length(pairs.rows) == 4
}
```

## 模块

[finite](src/finite.sp) 提供有序对 `Pair`、同构 `Iso`、有限枚举 `Enumeration`、计数 `count` 和自然数求和 `sum`。

`Enumeration.once` 保证：只认出指定元素的布尔谓词，在枚举中恰好命中一次。`product` 和 `pull` 分别为笛卡尔积和沿同构搬运的枚举构造这份证明，不要求任意类型都支持相等性判定。

## 开发

```sh
mise install --locked
mise run check
mise run test
```

参见[贡献指南](CONTRIBUTING.md)和 [MIT 许可证](LICENSE)。
