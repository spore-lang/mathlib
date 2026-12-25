# Spore Mathlib

用能运行的构造学习数学。每章都把例子、定理和定理需要的前提放在一起，先跑例子，再检查证明。

- [第一卷 · 把一张表切开以后](volume-1.md)：从共享下标到切口容量、整数最优方案和行独立性。
- [第二卷 · 从一张表到线性空间](volume-2.md)：第一章，给任意位数的跨线标签生成无遗漏、无重复的清单。
- [有限枚举、同构与自然数有限和](src/finite.sp) 是独立模块，不依赖张量的定义。

## 运行

只读教材无需安装工具。要运行代码，在仓库根目录用 [mise](https://mise.jdx.dev/) 安装锁定的 [Spore](https://github.com/spore-lang/spore) 工具链：

```sh
mise install --locked github:spore-lang/spore
mise exec -- spore run src/basis.sp
# ((8, 8, 4), (0, 1, 2, 3))
```

已有 `spore` 命令时，运行 `sh verify.sh` 即可检查全部证明、运行测试并对比原生和解释执行结果。教材不依赖其他 Spore 包，工具就绪后可以离线运行。要修改源码或讲义，请看[贡献指南](CONTRIBUTING.md)。

## 数学范围

取材自 [Arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)，是独立的 Spore 构造，不是 Lean 代码翻译。已证明的是二进制线网模型中代表行的零关系判据，不等同于一般张量的近似下界。每卷末尾说明哪些步骤仍需要外部数学结论。

## 许可

本仓库原创代码和讲义采用 [MIT 许可证](LICENSE)。引用的论文和其他外部材料不在此授权范围内。
