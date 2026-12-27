# chrono-harness-inputs

For a fresh base capture, Inputs supplies `baseline: true` and `endpoint` with `base`, `candidate` and `commit` to Registration. The commit must be the distinct base. This projection omits registered installed programs and their relative members. Ordinary files remain in scope. Reusing previous results still requires the original evidence.

[中文](README.zh-CN.md) · [Setup and checks](.chrono-harness/USAGE.md) · [Product SPEC](spec/catalog.json) · [SPEC protocol](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md)

Inputs captures the environment and file bytes a check needs at fixed Git commits. It transports those originals and builds the collection snapshot and receipt. The judges decide whether the change passes.

Inputs exchanges each FILEMAP, Routes and Registration query separately. The existing per-file and snapshot checks apply to the original bytes. Both directions select the file channel independently at 64 MiB or above a smaller pipe budget. The caller supplies a private directory in `CHRONO_BULK_V1`. Check the operation, length, file identity and SHA-256 before decoding. Only a successful process can return a file. Keep existing validation and never rerun a failed command to switch channels.

For capture, capture-delta, pair and compose, bind the offer to the command name and an empty stdin. The export includes the final newline and any report consumer declaration. The output file and its custody record remain unchanged.

## Start with one checkout

Install the selected tools using the [setup guide](.chrono-harness/USAGE.md). Run `mise exec -- chrono-inputs --help` to see the installed command forms. Use the build matching your host's Registration capabilities. For a host checkout H at commit OID, substitute its registered configuration path P and a fresh output path OUT in the host's state area.

```sh
chrono-inputs capture --host-root H --config P --commit OID --output OUT
```

For a separate baseline checkout, pass `--candidate-root /absolute/candidate --base B --candidate C --commit B` to capture or capture-delta. Keep --host-root at the baseline. The candidate reads both fixed registries. Inputs checks the baseline checkout root, HEAD and original files before capture. Omit --candidate-root for the current checkout.

Check the snapshot's commit, configuration identity, environment and files. Add `--unit ID` to restrict capture to one unit. Omit it to capture all registered host inputs. For outputs managed by the host's retention policy, add `--report-consumer ID`. Keep the returned `chrono-input-export/v1` handoff and release the consumer after use. For composition, the receipt is the primary output.

## Capture a change across checkouts

Use the same fixed base B and candidate C for both checkouts. In each checkout H set OID to its own commit. Use distinct output paths and provide the host's consumer ID for each managed export.

```sh
chrono-inputs capture-delta --host-root H --config P --base B --candidate C --commit OID --output OUT
chrono-inputs pair --host-root H --base-root HB --candidate-root HC --base-snapshot SB --candidate-snapshot SC --output PAIR
chrono-inputs compose --host-root H --config P --base B --candidate C --manifest M --output RESULT --receipt RECEIPT
```

Pair the two snapshots SB and SC from roots HB and HC. Pair retains both originals and bytes. Supply the collection manifest M referencing those originals to compose. Check the receipt against the source paths, digests, units and jobs.

| Situation | Capture decision |
| --- | --- |
| A host has execution units but the fixed change selects no tests globally | Detection runs default `capture-delta` once at each endpoint. Pair retains inputs even when no unit runs. |
| Tests are selected | Execution units provide originals. For a cross-platform collection job, collect its own platform's originals too, using `--scope collection` at each endpoint. |
| A local check requests a unit | Pass `--unit ID`. Selected units have collection coverage. Registration adds extra registered units to both projections. Never combine this option with `--scope collection`. |
| CI needs a historical release toolchain | In a separate base checkout use `--release-toolchains DIR --base B --candidate C --commit B` with capture or capture-delta. B and C must differ. Registration checks the selected files through `baseline-capture-plan-v1`. Keep live compiler capture on the candidate. |

### Follow the input selection

```text
Fixed B and C --> Filemap endpoint-tests --> selected and retired tests
              --> Routes global-selection --> units or retirement error
              --> Registration collection-inputs-v1 --> IDs per endpoint
              --> Registration capture-plan-v1 --> paths and identities
              --> Inputs capture-delta --> pair --> compose --> receipt
```

Put the [selected commands](.chrono-harness/USAGE.md) on PATH. Compose with units and capture-delta use the first three queries. Invalid registration or retirement stops composition. Capture checks configuration and required IDs through Registration. A single bound `chrono-harness git-facts-v1` session reads fixed documents and, for `reserved_files`, the endpoint tree. Registration expands concrete rows for planning, routing and collection.

The `required` array in `capture-plan-v1` is explicit even when empty. When present, leave unit unset. Registration validates the full fixed registry, rejects unknown IDs and resolves only installed inputs on that list. The returned set must agree. Only selected IDs may have `installed_paths`. Omit required for full or unit capture. Registration v0.1.21 and v0.1.22 reject this field. Deploy capture-delta with a version supporting the array.

Offline transport reads `chrono-input-snapshot/v1` through v3 directly and checks endpoints, selectors, file addresses and content identity. Without units, compose checks coverage from effective environment and file declarations at both endpoints. Pair can run offline with empty PATH when retention and logging are disabled. Registered external queries use `chrono-harness run-command-v1` for time and I/O limits. Hosts with custody use `retained-artifacts-v1` for storage and reader handoff. Rolling logs use `chrono-diagnostics cli-events-v1` for process and exit status.

### Combine CI jobs

A multi-unit manifest can provide verified `unit_job` values (unit and job) per source plus the actual `collection_job`. Compose checks CI-only GITHUB_JOB per unit and writes collection's identity to the composed snapshot. Units recording CHRONO_CHECK_SOURCE=ci may also declare that job variable for the alternative local capture method. Fixed jobs and other consumers require identical original values. Compare all other environment values individually. The receipt retains original paths, digests, units and jobs.

## File and platform reference

- **Installed tools.** Register the same program under `.chrono-harness/bin/` as a tool and a present input. In v5 omit both sha256 and length. Historical snapshots still use their original identity checks. Read original bytes from the absolute external installation path returned for its ID in `installed_paths`, verify the digest and publish the snapshot. Ordinary inputs keep their declared locations. In v5, `relative_to_tool` binds an installed member to a registered tool. Verify its fixed member path and actual digest.
- **Sysroot.** In v5 `relative_to_sysroot` binds the Verus launcher or a standalone native Rust compiler and target. Use `input-profile-v1` to identify credential names. Record missing variables and credentials as null in the same `inherited_environment` supplied to the plan and snapshot. Each required absolute path must end in the registered relative member path. Check regular file type, SHA-256 and length before retaining a blob.
- **Xcode.** For macOS set `xcrun_tool: true` and use clang or ld as location. Pass the snapshot environment to Registration and read the real executable through this plan's installed_paths. Verify SHA-256.
- **macOS SDK.** A v5 present input can specify `sdk_alias` with the selected platform and an SDK directory name such as MacOSX15.5.sdk for sdk_root. Then location, resolved and links[].path start with the SDK name relative to its parent. Fixed absolute declarations retain the absolute root. Keep the linker's request in location and record path and literal sibling target for each link in traversal order. Allow directory links only at the selected SDK root and its sibling SDK hops, and file links only at the endpoint. resolved points to the final regular file observed during capture.
- **SDK evidence.** The optional `sdk_aliases` map returns `{alias, sha256, length}` per required ID. The alias contains the observed absolute SDK root, link chain and endpoint. Bind relative declarations to that SDK parent and compare absolute declarations directly. Pass the snapshot environment, verify platform, every path, digest and length, then record sdk_alias in the v3 blob. Pair transports it with content. Compose checks fixed configuration. Registration must support both fields and recheck actual SDK selection in formal checks.
- **Linux.** A selected Linux x86_64 v5 profile may declare a present input with `system_alias`, and absolute location. Registration returns `{alias, sha256, length}` by ID in system_aliases. Capture binds the response to profile and platform, verifies retained bytes and rechecks chains before publishing v3. Pair carries the origin. Compose checks origin against the declaration and length against the original bytes.

<a id="输入暂存目录"></a>
## Troubleshoot and recover originals

Success exits 0. Command failures exit 2. For `E_USAGE` check command spelling, missing option values, duplicates and conflicting scope. For `E_INPUT_RETENTION` check that the primary output is covered and the named consumer is nonempty. For `E_INPUT_BLOB` recover the original referenced bytes and verify length and digest before repeating transport. Preserve the commit pair while correcting endpoint, tool or alias mismatches.

All four operations write to private `.chrono-harness/state/inputs/staging/operation-*` directories. They check digests, lengths, transport write limits, final originals and reader handoff. Published bytes lose staging links promptly. Success releases the directory. Final snapshots, receipts and inputs/blobs remain outside it. Export diagnostics within 24 hours of failure or interruption. Later allocations check identity and leases before reclaiming expired unused directories. Locked or unidentified directories, symlinks and old loose files stay untouched. Without another allocation, expired directories still occupy disk.

<a id="本地检查的保留窗口"></a>
## Verify an implementation change

Run `mise exec -- ./check.sh` on the committed change. FILEMAP selects checks against the fixed Git change. For the snapshot unit CI runs the product and independent boundary Verus roots and native tests. Collection reads original reports. Coverage outside registered proof roots remains unknown.

The local full check publishes `.chrono-harness/state/collection/check.json`. Export it and referenced originals outside the checkout within 24 hours and read them back. Successful Verus operations release libraries and dependencies after Projects reads them. Run `mise run harness-maintain-checks` to release expired successful reports once reading and delivery finish. Later rounds reclaim unreferenced originals. Without events or explicit maintenance, expired files remain.

Update behavior, acceptance criteria and prerequisites in the implementation PR. Maintain the [Chinese translation](spec/catalog.zh-CN.json) alongside the canonical English SPEC. From the entry repository run `mise exec -- chrono-spec list inputs`.
