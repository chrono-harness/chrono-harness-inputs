# chrono-harness-inputs 使用说明

[English](USAGE.md) · [产品使用](../README.zh-CN.md) · [产品规范](../spec/catalog.zh-CN.json)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

从固定版本读取检查输入。

## 安装与选版

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

首次检出运行 `mise trust` 和 `mise run harness-setup`。普通安装为每个已选 Chrono 命令解析最新公开正式版。[模板答案](template-answers.yml)的 `tool_install_channels` 为 `stable`，可用 `tool_versions` 指定单项通道或精确标签，并同步[安装请求](installer/request.json)。校验成功后，mise 从 `.chrono-harness/state/tool-selection/versions.toml` 读取所选版本和平台摘要。

临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` 可选择各工具最新测试版，也可以把 `preview` 换成 `stable` 或精确的 `v` 标签。再次运行普通安装即可恢复本仓选择。各分支、标签和 detached HEAD 使用相同规则。

CI 通过[固定组件 Action](ci/fixed-components/action.yml) 和 [install.sh](ci/install.sh) 安装检查工具，独立的 `chrono-inputs` 读取器取自[固定配方](../.config/mise/conf.d/chrono-harness.toml)。这份配方也提供本地安装前的默认值，并保留 Rust 和 Verus 配对。原生测试通过 `CHRONO_INPUTS_BIN` 运行候选二进制。采集及配对快照所用的实际发行版见检查准备记录。

开始任务时运行 `mise run harness-setup` 刷新根指南，成功后重新阅读本仓的 `AGENTS.md` 或 `CLAUDE.md`。[本仓开发步骤](../CLAUDE.md)采用英文，可对照[同版中文规则](https://github.com/chrono-harness/chrono-harness-instructions/blob/8ca5c8c09a47aeececce1a963678d4263520e0eb/rules.json)。

用 `mise exec -- chrono-pr pr-reminders` 查看本地提醒，再运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。

## 本仓验证

在准备好的主检出运行 `mise exec -- chrono-worktree start --host-root . --config .chrono-harness/worktree.json --kind feature --name TASK --path DESTINATION`。TASK 为短分支名，DESTINATION 为已有工作树外未占用的绝对路径。命令生成本地完整检查用于确定基线的来源回执。普通分离检出缺少此回执。在新检出中工作。

产品位于 [`crates/inputs`](../crates/inputs)。原生测试位于 [`crates/inputs-tests`](../crates/inputs-tests)。在仓库根目录运行 `mise exec -- ./check.sh` 执行本仓的检查。

`./check.sh` 无参数时先运行登记的安装器，再以调用方的 `PATH` 启动 Harness 检查，默认使用 `CHRONO_CHECK_SOURCE=local`。带原生检查参数时调用 Host Bootstrap 的 `component-check-v1` 并转交参数与 [原生检查配方](ci/native-check.json)。

开发机与 CI 按操作系统和架构选择检查配置，从 `PATH` 解析 Git 并保留本次版本与执行记录。原生检查使用 Bash 的 `pipefail`，并通过 Cargo、Rust 和 Rustfmt 构建及检查 Rust 2024 项目。编译器和 SDK 由实际工具链解析。`rust-toolchain.toml` 选择构建工具链，Verus 证明使用项目登记的输出协议。依赖准入沿用组织冻结的功能和最低版本要求。[冻结决策](https://github.com/chrono-harness/chrono-harness-main/pull/278)

## 失败恢复和保留

安装失败时先读原始错误，核对下载地址、校验值和平台，恢复后重跑相同的安装命令。检查失败时保留两端提交和失败的操作报告，修正输入后在新提交重跑登记检查。PR 的 `check` 通过后合入，再核对实际落地提交和推送检查。

原生检查入口用 `chrono-host-bootstrap native-scratch run PROGRAM [ARG ...]` 启动编译或测试。子程序从 `CHRONO_NATIVE_SCRATCH` 取得本次专用目录。成功且读者退出后即可回收；失败或中断的目录保留 86400 秒，仍持租约时继续保全。需要留存的诊断应在窗口内转存并核对摘要。

本仓在 [retention.json](retention.json) 中登记检查原件的保留策略。首次检出即可使用已提交的策略。运行 `mise run harness-maintain-checks` 维护检查报告和编译目录。

## 工作树自动维护

在主检出运行 `mise run harness-setup` 会安装[固定版本](maintenance-worker.toml)的维护程序，每两小时检查一次[本仓登记](cleanup.json)。关联工作树连续闲置六小时后，维护程序核对使用者并先保全源码。原分支保持不变。未解除保护的目录继续保留。需要恢复时按[工作树恢复说明](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理)读取回执中的原提交、暂存和工作区引用。

CI 和关联检出跳过安装。`CHRONO_WORKTREE_TIMER=off mise run harness-setup` 只跳过本次安装。停用已有服务请从主检出执行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`。
