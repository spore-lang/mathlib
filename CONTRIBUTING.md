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
- `test` 运行各模块和[独立应用](tests/consumer/spore.toml)的行为测试，再分别解释执行和原生运行应用。
- `mise run format` 会改写 Spore 源码。升级工具时运行 `mise lock --platform linux-x64,macos-arm64`，一并审阅版本和校验值。

根目录的 `spore.toml` 是包清单，不能当成应用入口。用 `mise run proofs` 检查源码格式及完整依赖图；单独测试一个模块时使用 `mise exec -- spore test src/finite.sp`。

[测试应用](tests/consumer/src/main.sp)通过路径依赖导入库，使用测试目录里的最小控制台平台，不需要另行检出其他仓库。新增公共模块时，在应用中用公开接口完成一个具体计算或证明，确认其他包可以使用它。

## 数学内容

1. 说清命题、定义域和前提，区分已经检查的结论与引用的外部定理。不要添加公理或占位符来消除证明义务。
2. 模块应能独立于具体应用复用。专题教材和应用代码放在库外。
3. 每个新模块提供可独立运行的 `test_*` 行为测试。修改证明时，尝试一个错误见证，确认检查器会拒绝它。

## 提交与审阅

提交和 PR 标题使用 [ZenDev](https://github.com/zendev-lab/zendev) 的 `zendev` 规范，例如
`✨ feat(finite): prove that products preserve enumeration`。
提交钩子会规范化能无歧义修正的消息。按 [PR 模板](.github/pull_request_template.md) 描述动机、解决方案与验证结果。
