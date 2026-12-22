<a id="chrono-harness-inputs-使用说明"></a>
# Developing chrono-harness-inputs

[中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [SPEC](../spec/catalog.json) · [Chrono Harness components](https://github.com/chrono-harness/chrono-harness-main)

Inputs captures check inputs at fixed revisions. Open development PRs against `dev`. Stable releases come from `main`.

## Install the selected tools

Run these commands at the root of a fresh checkout with mise installed.

```sh
mise trust
mise run harness-setup
```

Ordinary setup resolves each selected Chrono command to its latest public stable release. The [template answers](template-answers.yml) set `tool_install_channels` to `stable`. Use `tool_versions` for a per-tool channel or exact tag and keep the [installation request](installer/request.json) in sync. After verification, mise reads the chosen versions and platform checksums from `.chrono-harness/state/tool-selection/versions.toml`. Setup then refreshes the managed guide. Reread [CLAUDE.md](../CLAUDE.md) or its AGENTS.md alias after success.

For a temporary preview run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. Substitute `stable` or an exact `v` tag as needed. Run ordinary setup again to restore this repository's choices. Branches, tags and detached checkouts use the same rules.

CI uses [fixed component Actions](ci/fixed-components/action.yml) and [install.sh](ci/install.sh). Its independent `chrono-inputs` reader comes from the [pinned recipe](../.config/mise/conf.d/chrono-harness.toml). This recipe also supplies defaults before local setup and keeps Rust and Verus paired. The native tests exercise the candidate binary via `CHRONO_INPUTS_BIN`. Check the preparation records to see which installed release captured and paired the snapshots.

<a id="本仓验证"></a>
## Check a change

For a local full check, create a sibling checkout from the prepared main checkout with `mise exec -- chrono-worktree start --host-root . --config .chrono-harness/worktree.json --kind feature --name TASK --path DESTINATION`. Replace TASK with the short branch name and DESTINATION with an unused absolute path outside existing worktrees. This records the origin receipt used to select the fixed base. A plain detached checkout lacks that receipt. Work from the new checkout.

Edit the [product](../crates/inputs) and its [native tests](../crates/inputs-tests) together. Commit the change on a work branch, then run `mise exec -- ./check.sh` at the repository root. Without arguments the script runs the registered installer and starts Harness on the caller's PATH with CHRONO_CHECK_SOURCE defaulting to local. With native arguments it forwards them and the [recipe](ci/native-check.json) to Host Bootstrap's component-check-v1.

Local and CI checks select configuration by OS and architecture, resolve Git from PATH and retain its version and execution records. Native checks use Bash pipefail, Cargo, Rust and Rustfmt for Rust 2024. The toolchain resolves the compiler and SDK. rust-toolchain.toml selects the build toolchain. Verus uses the registered output protocol. Local and CI checks follow [the frozen dependency requirements](https://github.com/chrono-harness/chrono-harness-main/pull/278). Only explicit authorization from the decision owner can change their scope.

Read local reminders with `mise exec -- chrono-pr pr-reminders` and check GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA`. Wait for the required `check` result before merging. Verify the landed commit and push check.

## Recover and retain evidence

If installation fails, read the original error and check the platform, download URL and checksum. Restore access and run the same setup command. For a failed check, retain the commit pair and failing operation report. Correct the input, commit the fix and repeat the registered check.

Native checks launch compilers and tests with `chrono-host-bootstrap native-scratch run PROGRAM [ARG ...]`. Each child receives a private directory in `CHRONO_NATIVE_SCRATCH`. It can be reclaimed after success and reader exit. Failure or interruption retains it for 86,400 seconds, longer under an active lease. Export any needed diagnostics within that window and verify digests.

The committed [retention policy](retention.json) applies on first checkout. Run `mise run harness-maintain-checks` to maintain check reports and compilation directories.

<a id="工作树自动维护"></a>
## Automatic worktree maintenance

On a main checkout, `mise run harness-setup` installs the [pinned maintenance worker](maintenance-worker.toml). Every two hours it checks the [cleanup policy](cleanup.json). After six hours of inactivity in a linked checkout, it checks for users and preserves sources first. Original branches stay unchanged. Protected directories remain. For recovery use the original commit, staging and working tree references from the receipt as described in the [worktree recovery guide](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理).

CI and linked checkouts skip installation. Use `CHRONO_WORKTREE_TIMER=off mise run harness-setup` to skip installation for one invocation. To disable an existing service run `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree` from the main checkout.
