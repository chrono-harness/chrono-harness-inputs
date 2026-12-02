# chrono-harness-inputs

从固定版本读取检查输入。

在集成工作树运行 `mise exec -- ./check.sh`，按固定 Git 变更和本仓 FILEMAP 验证快照。选中快照单元时，CI 执行产品与独立边界两个 Verus 根和原生测试，汇总读取该单元原报告。未登记证明根的其他代码保留未知覆盖。

有执行单元的宿主运行 `compose` 时，在 PATH 中安装本仓 mise 清单固定的命令。inputs 将固定的 base 和 candidate 提交交给 `chrono-judge-filemap endpoint-tests`，再把它返回的测试和退役测试交给 `chrono-judge-routes global-selection`。再由 `chrono-judge-registration collection-inputs-v1` 返回两端所需输入。登记错误或无法退役的测试会使 compose 失败。capture 通过宿主 PATH 中的 chrono-judge-registration capture-plan-v1 核对配置选择和需要捕获的输入 ID。inputs 由同一个已绑定的 chrono-harness git-facts-v1 会话读取固定提交中的登记，按选择捕获环境和文件。v4 的 relative_to_tool 将安装成员绑定到显式登记的工具。采集器核对固定的成员路径和实际文件摘要。已登记的外部查询由 chrono-harness run-command-v1 限制执行时间、输入与输出。采用宿主保管策略时，通过 chrono-harness retained-artifacts-v1 写入、保留原件并交接报告消费者。未启用保管或日志的宿主可以在空 PATH 离线运行 pair。启用滚动日志时使用安装的 chrono-diagnostics cli-events-v1 记录业务进程和实际退出状态。

离线传输直接读取 `chrono-input-snapshot/v1` 至 `v3` 数据，核对端点、选择器、文件地址与内容身份。没有执行单元时，compose 仅按两端有效配置中的环境和文件声明核对覆盖。带执行单元时仍由上述判官解释完整登记。

采集已安装工具时，固定配置须把 `.chrono-harness/bin/` 中的同一个程序登记为工具和带 SHA-256 的 present 输入。注册判官可在捕获计划中返回该输入 ID 对应的外部安装文件绝对路径。采集器从该文件读取原字节，核对登记摘要，再发布快照。普通文件输入沿用其登记的位置。

v4 的 `relative_to_sysroot` 绑定登记的 Verus 工具、Rust 工具链和目标。采集器用 `input-profile-v1` 确定凭据名称，把未设置的变量和凭据记为 `null`，将同一份 `inherited_environment` 传给 `capture-plan-v1` 并写入快照。每个必需成员都要有本次计划返回的绝对路径，路径须以登记的相对成员路径结尾。采集验证普通文件、SHA-256 和 `length` 后保留 blob。

选用 macOS 配置的 v4 present 输入可登记 `sdk_alias`，其中 `platform` 是选中的平台，`sdk_root` 是链接器使用的绝对 SDK 根，`links` 按实际经过的顺序列出绝对 `path` 和链接原文 `target`，`resolved` 是最终普通文件的绝对路径。每个链接目标是同级名称。目录链接只允许出现在选中的 SDK 根及其同级 SDK 跳转，文件链接只允许出现在终点。原 `location` 保持链接器请求的地址，`sha256` 固定最终文件内容。

`capture-plan-v1` 的可选 `sdk_aliases` 按 required 输入 ID 返回 `{alias, sha256, length}`。`alias` 与固定声明逐项一致，SDK 根来自实际工具选择。采集器向该查询传递快照使用的 `inherited_environment`，核对实际平台、每级路径、文件摘要与长度后，在 v3 blob 记录保存 `sdk_alias`。`pair` 运输该字段及内容，`compose` 将该字段与固定配置核对。采用前，登记器须支持该捕获计划和快照字段，并在正式检查中复核实际 SDK 选择。

## 本地检查的保留窗口

本仓的本地完整检查在 `.chrono-harness/state/collection/check.json` 发布报告。需要保留的结果应在 24 小时内将报告及其引用的原件转存至检出外，并从接收位置读回。各 Verus 操作的编译库和依赖文件由项目判官读取，成功后由当前操作释放。

运行 `mise run harness-maintain-checks` 可执行一轮本仓的检查产物维护。已到期的成功报告在读取和交付义务结束后释放，后续维护轮次回收失去引用的原件。没有业务事件或显式维护时，到期的文件会继续占用磁盘。

在实现 PR 中更新本产品能力的行为、验收条件和前置依赖。可在组织入口运行 `python3 spec/query.py list inputs` 浏览本仓条款。[本产品规范](spec/catalog.json) · [SPEC 协议](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md)
