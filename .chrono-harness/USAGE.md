<a id="chrono-harness-inputs-使用说明"></a>
# Developing chrono-harness-inputs

[中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [SPEC](../spec/catalog.json) · [Chrono Harness components](https://github.com/chrono-harness/chrono-harness-main)

Inputs captures check inputs at fixed revisions. Open development PRs against `dev`. Stable releases come from `main`.

## Install the pinned tools

Run these commands at the root of a fresh checkout with mise installed.

```sh
mise trust
mise run harness-setup
```

Setup installs the [pinned recipe](../.config/mise/conf.d/chrono-harness.toml) and refreshes the managed guide. Reread [CLAUDE.md](../CLAUDE.md) or its AGENTS.md alias after success. The [template answers](template-answers.yml) can set `tool_versions` to stable, preview or an exact tag per tool.

For a temporary preview run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. Each selected organization tool resolves its own latest preview. Substitute `stable` or an exact `v` tag as needed. Run ordinary setup again to restore this repository's choices. Branches, tags and detached checkouts use the same rules. CI installs registered check tools through [install.sh](ci/install.sh).

<a id="本仓验证"></a>
## Check a change

Edit the [product](../crates/inputs) and its [native tests](../crates/inputs-tests) together. Commit the change on a work branch, then run `mise exec -- ./check.sh` at the repository root. Without arguments the script runs the registered installer and starts Harness on the caller's PATH with CHRONO_CHECK_SOURCE defaulting to local. With native arguments it forwards them and the [recipe](ci/native-check.json) to Host Bootstrap's component-check-v1.

Local and CI checks select configuration by OS and architecture, resolve Git from PATH and retain its version and execution records. Native checks use Bash pipefail, Cargo, Rust and Rustfmt for Rust 2024. The toolchain resolves the compiler and SDK. rust-toolchain.toml selects the build toolchain. Verus uses the registered output protocol. Local and CI checks follow [the frozen dependency requirements](https://github.com/chrono-harness/chrono-harness-main/pull/278). Only explicit authorization from the decision owner can change their scope.

Read local reminders with `mise exec -- chrono-pr pr-reminders` and check GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA`. Wait for the required `check` result before merging. Verify the landed commit and push check.

## Recover and retain evidence

If installation fails, read the original error and check the platform, download URL and checksum. Restore access and run the same setup command. For a failed check, retain the commit pair and failing operation report. Correct the input, commit the fix and repeat the registered check.

Native checks launch compilers and tests with `chrono-host-bootstrap native-scratch run PROGRAM [ARG ...]`. Each child receives a private directory in `CHRONO_NATIVE_SCRATCH`. It can be reclaimed after success and reader exit. Failure or interruption retains it for 86,400 seconds, longer under an active lease. Export any needed diagnostics within that window and verify digests.

The committed [retention policy](retention.json) applies on first checkout. Run `mise run harness-maintain-checks` to maintain check reports and compilation directories.
