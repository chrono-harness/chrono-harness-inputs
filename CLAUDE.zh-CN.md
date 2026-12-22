# chrono-harness-inputs 工作说明

[English](CLAUDE.md) · [Chrono Harness 组件入口](https://github.com/chrono-harness/chrono-harness-main)

本仓从固定版本采集检查输入。命令与示例见[产品指南](README.zh-CN.md)，工具安装和 PR 查询见[开发指南](.chrono-harness/USAGE.zh-CN.md)。

## 本仓开发

日常 PR 提交到 `dev`，正式版从 `main` 发布。首次检出时在仓库根目录依次运行以下命令。

```sh
mise trust
mise run harness-setup
```

[产品实现](crates/inputs)和[原生测试](crates/inputs-tests)由本仓维护。在工作树根目录运行 `mise exec -- ./check.sh` 验证已提交的变更。普通安装为[安装请求](.chrono-harness/installer/request.json)中的每个 Chrono 命令选择最新公开正式版。保持[模板答案](.chrono-harness/template-answers.yml)与请求一致。[mise 配方](.config/mise/conf.d/chrono-harness.toml)保留 CI 的独立快照读取器和 Rust、Verus 配对的固定版本。

## 基础指令

本仓的[规则选择](.chrono-harness/rules.json)为 `{"mode":"all"}`，采用当前和以后新增的全部规则。可直接阅读[本次采用的 31 条规则的中文原文](https://github.com/chrono-harness/chrono-harness-instructions/blob/8ca5c8c09a47aeececce1a963678d4263520e0eb/rules.json)。按规则 ID 与[英文指南](CLAUDE.md)中的生成块逐项对应。

要排除部分规则，在 `all` 模式设置 `exclude`。要只选部分规则，使用 `only` 模式并填写 `include`。使用 `{"mode":"off"}` 可关闭继承。

开始工作时运行 `mise run harness-setup`。它按本仓选择的语言刷新 `CLAUDE.md` 的生成块，`AGENTS.md` 链接到同一文件。成功后重新阅读生效的指南。上游不可用时，安装命令会报告失败并保留原文。恢复后重跑同一命令。修改规则须先修改登记源并重新生成。生成成功仅表示生成步骤完成，仍须按要求执行检查。

规则的来源和许可见[来源说明](docs/licenses/methodology-attribution.zh-CN.md)和 [Apache 2.0](docs/licenses/trureturing-Apache-2.0.txt)。

## 本仓追加指令

本仓的补充说明写在生成块外，同步维护中英文两份指南。
