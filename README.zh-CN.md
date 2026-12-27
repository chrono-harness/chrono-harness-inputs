# chrono-harness-inputs

新采集基线时，Inputs 向登记器传入 `baseline: true` 和带 `base`、`candidate`、`commit` 的 `endpoint`。采集提交必须等于基线且与候选不同。投影省去已登记的安装程序及相对安装成员，普通文件仍按原范围采集。复用旧结果仍须提供原始证据。

[English](README.md) · [安装与检查](.chrono-harness/USAGE.zh-CN.md) · [中文规范](spec/catalog.zh-CN.json)

从固定版本读取检查输入。快照保存环境与原始文件字节。判官负责判断变更是否通过。

Inputs 与 FILEMAP、Routes、Registration 分别协商每次查询。单件文件和快照仍按原字节校验。 请求和响应各自按编码后的长度选择通道。达到 64 MiB 或超出更小的管道预算时，使用调用方通过 `CHRONO_BULK_V1` 指定的私有目录。解码前核对操作、长度、文件身份与 SHA-256。进程成功后才接受响应文件，保留业务检查，失败时不重跑命令。

capture、capture-delta、pair 和 compose 按命令名称绑定空标准输入。回显保留末尾换行和适用的报告消费者声明。输出文件和托管记录不变。

## 从一个检出开始

按安装指南准备工具，运行 `mise exec -- chrono-inputs --help` 查看已安装版本的用法。将 H 换成宿主检出根，OID 换成当前固定提交，P 换成登记的配置路径，OUT 指向宿主状态目录下的新文件。

```sh
chrono-inputs capture --host-root H --config P --commit OID --output OUT
```

在独立基线检出执行 capture 或 capture-delta 时传入 `--candidate-root /absolute/candidate --base B --candidate C --commit B`，--host-root 保持指向基线。候选负责读取两个固定端点，Inputs 在采集前核对基线检出根、HEAD 和登记文件原件。当前检出采集省略 --candidate-root。

核对快照的提交、配置身份、环境和文件。省略 `--unit ID` 采集整个宿主，指定后只采集该单元。保管策略覆盖输出时加上 `--report-consumer ID`，接受 `chrono-input-export/v1` 交接并在使用后释放使用方声明。组合的主要输出是回执。

## 采集变更两端

基线 HB 和候选 HC 使用同一对 B、C，各端将 H 和 OID 换成本端检出和提交，分别生成快照 SB、SC。配对后，在组合清单 M 中引用原件，核对回执的路径、摘要、单元与作业。受保管输出按上文补充使用方。

```sh
chrono-inputs capture-delta --host-root H --config P --base B --candidate C --commit OID --output OUT
chrono-inputs pair --host-root H --base-root HB --candidate-root HC --base-snapshot SB --candidate-snapshot SC --output PAIR
chrono-inputs compose --host-root H --config P --base B --candidate C --manifest M --output RESULT --receipt RECEIPT
```

有执行单元且固定 DELTA 的测试选择为空时，CI 检测作业在各自固定检出运行一次 `chrono-inputs capture-delta --host-root H --config P --base B --candidate C --commit OID --output P`。两个调用使用相同的 B 和 C，OID 取各自的检出提交。该命令复用 compose 的三项查询，以对应端点的输入 ID 投影采集该端点的环境与文件。检测作业用 `pair` 保留两份快照及其原始字节，供汇总的 `compose` 引用。路径纳入宿主保管策略时，生产和配对均按 CLI 的 `--report-consumer` 交接。选中测试时由执行单元提供原件。本地显式单元可使用 `capture-delta --unit ID`。固定 DELTA 已选该单元时，其采集范围与 `--scope collection` 相同。额外请求已登记单元时，Registration 将该单元并入同一对端点的投影。日常 `capture` 省略 `--unit` 时采集宿主登记的全部输入，指定 `--unit` 时采集该单元范围。

跨平台业务单元和汇总作业各自提供原件。汇总作业可对同一对固定提交运行上述命令并指定 `--scope collection`，按本机登记的已选测试与执行环境采集其端点输入。检测作业使用默认范围。

CI 在独立的基线检出中可为 `capture` 或 `capture-delta` 提供 `--release-toolchains DIR`，同时传入 `--base B --candidate C --commit B`。B 和 C 必须是两个不同的固定提交。Inputs 将既有输入选择、登记文件和发行目录传给当前 Registration 的 `baseline-capture-plan-v1`，核对返回的映射，再将文件存入该端点的快照。候选端使用原来的编译器采集入口。

## 输入选择与组合

有执行单元的宿主运行 `compose` 时，将本仓 mise 选定的命令放入 PATH。inputs 将固定的 base 和 candidate 提交交给 `chrono-judge-filemap endpoint-tests`，再把它返回的测试和退役测试交给 `chrono-judge-routes global-selection`。再由 `chrono-judge-registration collection-inputs-v1` 返回两端所需输入。登记错误或无法退役的测试会使 compose 失败。capture 通过宿主 PATH 中的 chrono-judge-registration capture-plan-v1 核对配置选择和需要捕获的输入 ID。inputs 由同一个已绑定的 chrono-harness git-facts-v1 会话读取固定提交中的登记，按选择捕获环境和文件。根 FILEMAP 声明 reserved_files 时，inputs 从同一会话读取该端点的 Git 树，将登记判官展开的具体文件用于捕获计划、路由和收集输入。v5 的 relative_to_tool 将安装成员绑定到显式登记的工具。采集器核对固定的成员路径和实际文件摘要。已登记的外部查询由 chrono-harness run-command-v1 限制执行时间、输入与输出。采用宿主保管策略时，通过 chrono-harness retained-artifacts-v1 写入、保留原件并交接报告消费者。未启用保管或日志的宿主可以在空 PATH 离线运行 pair。启用滚动日志时使用安装的 chrono-diagnostics cli-events-v1 记录业务进程和实际退出状态。

`capture-delta` 依赖 Registration 的 `capture-plan-v1` 接受可选的 `required` 输入 ID 数组。存在该字段时，`unit` 必须为空。Registration 校验完整的固定登记、拒绝未登记 ID，随后只解析和读取所列 ID 对应的已安装输入。空数组也是显式选择。返回的 `required` 必须与请求相同，且 `installed_paths` 只能为所列 ID 提供路径。缺少该字段时沿用已有全量或单元计划。Registration v0.1.21 和 v0.1.22 均拒绝该字段，部署本入口需要提供这一协议能力的 Registration 版本。

离线传输直接读取 `chrono-input-snapshot/v1` 至 `v3` 数据，核对端点、选择器、文件地址与内容身份。没有执行单元时，compose 仅按两端有效配置中的环境和文件声明核对覆盖。带执行单元时仍由上述判官解释完整登记。

多个 CI 单元的组合清单可为每个来源提供已核实的 `unit_job`（`unit`、`job`），并提供实际集合入口 `collection_job`。组合按单元核对 CI 采集专用的 `GITHUB_JOB`，并在组合快照中使用集合自己的作业身份。记录了 `CHRONO_CHECK_SOURCE=ci` 的单元允许其本地备选采集方法也登记这个值。固定的作业名和其他使用方需要各份原件具有相同的作业名。其余环境值仍逐项核对。回执保留原始快照路径、摘要、来源单元与作业。

## 文件与平台

采集已安装工具时，固定配置须把 `.chrono-harness/bin/` 中的同一个程序登记为工具和 present 输入。v5 不填写 sha256 和 length。历史快照仍按原契约核验。注册判官可在捕获计划中返回该输入 ID 对应的外部安装文件绝对路径。采集器从该文件读取原字节，核对本次观察摘要，再发布快照。普通文件输入沿用其登记的位置。

v5 的 `relative_to_sysroot` 绑定登记的 Verus 启动器或独立的原生 Rust 编译器，以及所选目标。采集器用 `input-profile-v1` 确定凭据名称，把未设置的变量和凭据记为 `null`，将同一份 `inherited_environment` 传给 `capture-plan-v1` 并写入快照。每个必需成员都要有本次计划返回的绝对路径，路径须以登记的相对成员路径结尾。采集验证普通文件、SHA-256 和 `length` 后保留 blob。

macOS 平台选用的 `clang` 和 `ld` 可用 `xcrun_tool: true` 登记，`location` 填工具名。采集器向登记器传递快照的环境，通过本次计划的 `installed_paths` 读取真实可执行文件并核对 SHA-256。

选用 macOS 配置的 v5 present 输入可登记 `sdk_alias`，其中 `platform` 是选中的平台，`sdk_root` 可写 SDK 目录名（如 `MacOSX15.5.sdk`），此时 `location`、`resolved` 和各级 `links[].path` 均相对于该 SDK 的父目录，首段包含实际 SDK 目录名。固定绝对位置的声明继续使用绝对 SDK 根，`links` 按实际经过的顺序列出 `path` 和链接原文 `target`，`resolved` 指向最终普通文件。每个链接目标是同级名称。目录链接只允许出现在选中的 SDK 根及其同级 SDK 跳转，文件链接只允许出现在终点。原 `location` 保持链接器请求的地址，采集时记录最终文件摘要。

`capture-plan-v1` 的可选 `sdk_aliases` 按 required 输入 ID 返回 `{alias, sha256, length}`。`alias` 保存此次选择的绝对 SDK 根、链接链和终点。相对声明以观测到的 SDK 父目录绑定每个成员，绝对声明逐项比对。采集器向该查询传递快照使用的 `inherited_environment`，核对实际平台、每级路径、文件摘要与长度后，在 v3 blob 记录保存 `sdk_alias`。`pair` 运输该字段及内容，`compose` 将该字段与固定配置核对。采用前，登记器须支持该捕获计划和快照字段，并在正式检查中复核实际 SDK 选择。

Linux x86_64 的 v5 平台配置可在 `present` 输入声明 `system_alias`和绝对地址 `location`。登记器在 `system_aliases` 中按输入 ID 返回 `{alias, sha256, length}`。采集器核对配置、平台与保留字节，发布 v3 快照前再检查链接链。配对保留来源，组合时按声明检查来源，按原件核对长度。

## 输入暂存目录

成功退出 0，命令失败退出 2。遇到 `E_USAGE` 核对命令拼写、缺值、重复参数和范围冲突。`E_INPUT_RETENTION` 时检查主要输出是否受保管、使用方名称是否为空。`E_INPUT_BLOB` 时找回引用的原始文件并核对长度与摘要，再次传输。修正端点、工具和别名问题时保留原提交对。

`capture`、`capture-delta`、`pair` 和 `compose` 使用检出内 `.chrono-harness/state/inputs/staging/operation-*` 下的专属目录。该目录只供本轮操作写入。输入摘要、长度、传输时的写入边界、最终原件和读者交接仍按业务合同核对。成功发布的字节及时解除暂存链接，操作成功后释放目录。最终快照、回执和 `inputs/blobs` 在目录外保留。

失败或中断后，需长期留存的诊断请在 24 小时内转存。下一次分配目录时，Inputs 检查目录身份和使用锁，回收到期且已无使用者的目录。仍持锁、身份不明、符号链接和旧版散落的文件不自动认领。没有后续分配时，到期目录仍会占用空间。

## 本地检查的保留窗口

在集成工作树运行 `mise exec -- ./check.sh`，按固定 Git 变更和本仓 FILEMAP 验证快照。选中快照单元时，CI 执行产品与独立边界两个 Verus 根和原生测试，汇总读取该单元原报告。未登记证明根的其他代码保留未知覆盖。

本仓的本地完整检查在 `.chrono-harness/state/collection/check.json` 发布报告。需要保留的结果应在 24 小时内将报告及其引用的原件转存至检出外，并从接收位置读回。各 Verus 操作的编译库和依赖文件由项目判官读取，成功后由当前操作释放。

运行 `mise run harness-maintain-checks` 可执行一轮本仓的检查产物维护。已到期的成功报告在读取和交付义务结束后释放，后续维护轮次回收失去引用的原件。没有业务事件或显式维护时，到期的文件会继续占用磁盘。

在实现 PR 中更新本产品能力的行为、验收条件和前置依赖。可在组织入口运行 `mise exec -- chrono-spec list inputs` 浏览本仓条款。[英文规范](spec/catalog.json) · [SPEC 协议](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md)，并同步维护[中文规范](spec/catalog.zh-CN.json)。
