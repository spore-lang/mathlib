# 贡献指南

## 本地验证

在仓库根目录执行。工具版本由 [mise.toml](mise.toml) 管理，锁文件覆盖 Linux x64 和 macOS ARM64。
首次安装工具及准备检查环境需要网络。

```sh
mise install --locked
mise run setup
mise run check
mise run test
```

- `setup` 仅为当前仓库注册 `pre-commit` 和 `commit-msg` 钩子。
- `check` 校验工具锁、配置、文档和工作流，用 Spore 检查格式和证明，不修改源码。
- `test` 并行运行四项任务：各模块测试、[独立应用](tests/consumer/spore.toml)测试，以及应用的解释执行和原生执行。`test:modules` 在独立进程中测试每个文件。本地默认同时运行两个模块，可用 `MISE_JOBS` 调整并发数，上限为四个。CI 在独立的模块测试任务中使用四个进程。内存有限时用 `MISE_JOBS=1 mise run test` 让任务和模块都串行运行。
- `mise run format` 会改写 Spore 源码。升级工具时运行 `mise lock --platform linux-x64,macos-arm64`，一并审阅版本和校验值。

根目录的 `spore.toml` 是包清单，不能当成应用入口。用 `mise run proofs` 检查源码格式及完整依赖图；单独测试一个模块时使用 `mise exec -- spore test src/finite.sp`。

[测试应用](tests/consumer/src/main.sp)通过路径依赖导入库，使用测试目录里的最小控制台平台，不需要另行检出其他仓库。新增公共模块时，在应用中用公开接口完成一个具体计算或证明，确认其他包可以使用它。

## 双语 API 文档

在模块开头用 `@doc.module("…")` 写英文概要，在每个公开声明（含字段）前用 `##` 说明用途、前提和边界。
[文档配置](src/docs.toml)指定英文为源语言，简体中文译文按模块放在 `src/locales/zh-Hans/<模块名>.toml`，例如 [fold](src/locales/zh-Hans/fold.toml)。

```sh
mise exec -- spore doc --stdlib src -f review
mise exec -- spore doc --stdlib src -l zh-Hans -f report
mise run check
```

从 `review` 输出中按 `kind:name` 找到对应条目。核对英文、签名和译文后再更新 `based_on`，保留行内代码和链接目标。
`report` 显示翻译状态；`check` 通过 `prek` 严格检查源文档和译文，缺失或过期都会报错。

## 数学内容

1. 说清命题、定义域和前提，区分已经检查的结论与引用的外部定理。不要添加公理或占位符来消除证明义务。
2. 模块应能独立于具体应用复用。专题教材和应用代码放在库外。
3. 每个新模块提供可独立运行的 `test_*` 行为测试。修改证明时，尝试一个错误见证，确认检查器会拒绝它。

## 公共接口的审阅标准

- **前提**：指出每条定律在哪一步使用。能分段计算不代表能换序；能判定相等不代表能列举全部元素。将额外定律作为原结构上的证据传入，避免为每种组合再定义一套运算。
- **复用**：先检查是否已有同态、逐项相等或换元定理。优先让具体证明成为通用定理的实例，例如 [点积的奇偶性与减半](src/vector.sp) 共用 [同态保持有限积](src/fold.sp)。
- **透明性**：`pub` 导出名称。只有当跨模块归约是接口的一部分时才加 `open`，例如从积半模中读出向量类型，或从映射后的展开中取回原系数。其余性质优先通过定理提供。
- **可组合性**：除数值例子外，在独立应用中用未指定的输入组合公共证明。不要依赖私有实现化简到某个常量。纯证明只在允许擦除的位置标记 `erased`；普通定理函数仍需读取的证据不能放入擦除字段。
- **边界**：验证空输入、重复项、非交换实例等能区分相邻命题的例子。外部项目可以帮助发现缺口，但保留库内可独立运行的最小复现，不将下游项目列为构建依赖。

参考 [Lean Mathlib 的列表积](https://github.com/leanprover-community/mathlib4/blob/28937b8d861110361b10e1743d8059f5ce64e728/Mathlib/Algebra/BigOperators/Group/List/Basic.lean) 区分定理的代数前提，参考 [Agda 标准库](https://github.com/agda/agda-stdlib/blob/abf5762b78bfe9c7e924d84cd79b1fd80a0b85dc/src/Algebra/Structures.agda) 和 [Cubical Agda](https://github.com/agda/cubical/blob/374ed7622f9f22181c4dd7e4baa3cd0396d5c83e/Cubical/Algebra/Monoid/Base.agda) 分离运算与定律。对照 [Rattle 的 AnTT Mathlib 指南](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/GUIDE.md) 检查读者能否从命题找到用法。这些是设计参考，不是 Spore 证明的前提。

## 提交与审阅

提交和 PR 标题使用 [ZenDev](https://github.com/zendev-lab/zendev) 的 `zendev` 规范，例如
`✨ feat(finite): prove that products preserve enumeration`。
提交钩子会规范化能无歧义修正的消息。按 [PR 模板](.github/pull_request_template.md) 描述动机、解决方案与验证结果。
