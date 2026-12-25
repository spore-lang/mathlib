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
- `test` 运行 [verify.sh](verify.sh)，执行每个模块的 `test_*` 并对比各章的原生和解释执行结果。
- `mise run format` 会改写 Spore 源码。升级工具时运行 `mise lock --platform linux-x64,macos-arm64`，一并审阅版本和校验值。

若要试用本地编译器而不修改锁文件，运行 `SPORE=/absolute/path/to/spore sh verify.sh`。

## 数学内容

1. 说清命题、定义域和前提，区分已经检查的结论与引用的外部定理。不要添加公理或占位符来消除证明义务。
2. 在讲义里给出可手算的小例子，链接到对应的定义或证明。形式化范围有变化时同步更新讲义。
3. 每个新模块提供可独立运行的 `test_*` 行为测试。若有 `main`，将模块名加入 `verify.sh` 的章节清单。修改证明时，尝试一个错误见证，确认检查器会拒绝它。

## 提交与审阅

提交和 PR 标题使用 [ZenDev](https://github.com/zendev-lab/zendev) 的 `zendev` 规范，例如
`✨ feat(finite): prove that products preserve enumeration`。
提交钩子会规范化能无歧义修正的消息。按 [PR 模板](.github/pull_request_template.md) 描述动机、解决方案与验证结果。
