#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::policy;
#[cfg(not(verus_keep_ghost))]
use chrono_inputs as policy;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, vpanic as panic};

verus! {
#[cfg(verus_keep_ghost)]
fn base_capture_stops_before_head_and_requires_both_files(bytes: &[u8]) {
    use policy::{base_configuration, checked_checkout, original_bytes};
    let wrong = checked_checkout(Ok(false),
        || -> (r: Result<bool,String>) requires false, { Ok(true) });
    let failed = checked_checkout(Err("unavailable".to_string()),
        || -> (r: Result<bool,String>) requires false, { Ok(true) });
    let changed = checked_checkout(Ok(true),
        || -> (r: Result<bool,String>) ensures r == Ok(false), { Ok(false) });
    assert(wrong matches Err(e) && e@ == "E_INPUT_SCOPE: base checkout root differs"@);
    assert(failed matches Err(e) && e@ == "unavailable"@);
    assert(changed matches Err(e) && e@ == "E_INPUT_SCOPE: base checkout HEAD differs"@);
    let missing_entry = base_configuration(false, true);
    let missing_effective = base_configuration(true, false);
    let complete = base_configuration(true, true);
    assert(missing_entry.is_err() && missing_effective.is_err() && complete.is_ok());
    let same = original_bytes(Some(bytes), bytes);
    let absent = original_bytes(None, bytes);
    let changed = original_bytes(Some(&[97u8, 0, 98]), &[97u8, 0, 99]);
    assert(same && !absent && !changed);
}

#[cfg(verus_keep_ghost)]
fn capture_scope_and_schema_follow_explicit_inputs() {
    use policy::DeltaScope;
    proof { reveal_strlit("unit"); reveal_strlit(""); }
    if !matches!(DeltaScope::from_options(None, None), Ok(DeltaScope::Detector))
        || !matches!(DeltaScope::from_options(Some("collection"), None), Ok(DeltaScope::Collection))
        || !matches!(DeltaScope::from_options(None, Some("unit")), Ok(DeltaScope::Unit(_)))
        || !matches!(DeltaScope::from_options(Some("collection"), Some("unit")), Err(_))
        || !matches!(DeltaScope::from_options(None, Some("")), Err(_)) { panic!(); }
    let first = policy::snapshot_schema_for(1, false);
    let second = policy::snapshot_schema_for(2, false);
    let bound = policy::snapshot_schema_for(1, true);
    assert(first@ == "chrono-input-snapshot/v1"@);
    assert(second@ == "chrono-input-snapshot/v2"@);
    assert(bound@ == "chrono-input-snapshot/v3"@);
}

#[cfg(verus_keep_ghost)]
fn only_exact_error_blocks_routes(findings: &[policy::Finding], at: usize)
    requires at < findings.len(),
{
    let rejected = policy::contains_error(findings);
    proof {
        if findings[at as int].level_view() == "error"@ { assert(rejected); }
        if forall|i: int| 0 <= i < findings.len() ==>
            #[trigger] findings[i].level_view() != "error"@ { assert(!rejected); }
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn query_status_and_empty_diagnostics() {
    proof { reveal_strlit(""); reveal_strlit("\n"); }
    let empty: [policy::Finding; 0] = [];
    let no_findings = !policy::contains_error(&empty);
    let ok = policy::query_succeeded(0);
    let positive = policy::query_succeeded(2);
    let negative = policy::query_succeeded(-1);
    let absent = policy::has_diagnostic("");
    let newline = policy::has_diagnostic("\n");
    if !no_findings || !ok || positive || negative || absent || !newline { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn delta_capture_admits_only_the_requested_fixed_checkout() {
    use policy::composition::CompositionEndpoint::{Base, Candidate};
    proof {
        reveal_strlit("base"); reveal_strlit("candidate"); reveal_strlit("other");
        assert("base"@.len() == 4);
        assert("candidate"@.len() == 9);
        assert("other"@.len() == 5);
    }
    let base = policy::delta_capture_endpoint("base", "base", "candidate");
    let candidate = policy::delta_capture_endpoint("candidate", "base", "candidate");
    let other = policy::delta_capture_endpoint("other", "base", "candidate");
    let same = policy::delta_capture_endpoint("base", "base", "base");
    if !matches!(base, Some(Base)) || !matches!(candidate, Some(Candidate))
        || !matches!(other, None) || !matches!(same, Some(Candidate)) { panic!(); }
}

}

#[cfg(not(verus_keep_ghost))]
use chrono_inputs::test_support as selection;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};

#[cfg(not(verus_keep_ghost))]
#[test]
fn routes_only_after_a_complete_selection_without_errors() {
    let protocol = json!({"timeout_seconds":3, "stdout_limit_bytes":4096});
    let env = BTreeMap::from([("PATH".into(), "/fixed".into())]);
    for (levels, blocked) in [
        (vec![], false),
        (vec!["warning", "Error", "error "], false),
        (vec!["warning", "error", "notice"], true),
        (vec!["error", "error"], true),
    ] {
        let findings: Vec<_> = levels
            .iter()
            .enumerate()
            .map(|(i, level)| {
                json!({"code":format!("C{i}"), "level":level, "message":format!("message {i}"),
                   "delta_refs":["/request"], "causes":[]})
            })
            .collect();
        let mut calls = Vec::new();
        let selected =
            selection::selected_tests(&json!({}), json!({}), &protocol, &env, |command, input| {
                calls.push(command.program.clone());
                match command.program.as_str() {
                    "chrono-judge-filemap" => Ok((
                        0,
                        serde_json::to_vec(&json!({
                            "tests":["current"], "retired_tests":["retired"], "findings":findings
                        }))
                        .unwrap(),
                        vec![],
                    )),
                    "chrono-judge-routes" => {
                        let request: Value = serde_json::from_slice(input).unwrap();
                        assert_eq!(request["tests"], json!(["current"]));
                        assert_eq!(request["retired_tests"], json!(["retired"]));
                        Ok((0, br#"["selected"]"#.to_vec(), vec![]))
                    }
                    other => panic!("unexpected command {other}"),
                }
            });
        if blocked {
            let error = selected.unwrap_err();
            let actual: Vec<Value> =
                serde_json::from_str(error.strip_prefix("E_COMPOSE_SELECTION: ").unwrap()).unwrap();
            assert_eq!(actual, findings);
            assert_eq!(calls, ["chrono-judge-filemap"]);
        } else {
            assert_eq!(selected.unwrap(), ["selected".to_owned()].into());
            assert_eq!(calls, ["chrono-judge-filemap", "chrono-judge-routes"]);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn sends_fixed_commits_to_filemap_and_its_test_ids_to_routes() {
    let commits = json!({"config":"cfg","base":"old","candidate":"new"});
    let docs = json!({"config":"cfg","base":{"cfg":{"a":1}},"candidate":{"cfg":{"b":2}}});
    let protocol = json!({"timeout_seconds":9,"stdout_limit_bytes":8192});
    let env = BTreeMap::from([
        ("PATH".into(), "/installed".into()),
        ("HOST_DECLARED".into(), "value".into()),
    ]);
    let mut calls = Vec::new();
    let selected =
        selection::selected_tests(&commits, docs.clone(), &protocol, &env, |cmd, input| {
            calls.push(cmd.program.clone());
            assert_eq!((cmd.timeout_seconds, cmd.output_limit_bytes), (9, 8192));
            let req: Value = serde_json::from_slice(input).unwrap();
            match cmd.program.as_str() {
                "chrono-judge-filemap" => {
                    assert_eq!(cmd.args, ["endpoint-tests"]);
                    assert_eq!(req, commits);
                    assert_eq!(cmd.env, env);
                    Ok((
                        0,
                        br#"{"tests":["test:a"],"retired_tests":["test:old"],"findings":[]}"#
                            .to_vec(),
                        vec![],
                    ))
                }
                "chrono-judge-routes" => {
                    assert_eq!(cmd.args, ["global-selection"]);
                    assert_eq!(cmd.env.len(), 1);
                    assert_eq!(cmd.env["PATH"], "/installed");
                    let mut expected = docs.clone();
                    expected["tests"] = json!(["test:a"]);
                    expected["retired_tests"] = json!(["test:old"]);
                    assert_eq!(req, expected);
                    Ok((0, br#"["test:a","test:replacement"]"#.to_vec(), vec![]))
                }
                _ => panic!("unexpected tool {}", cmd.program),
            }
        })
        .unwrap();
    assert_eq!(calls, ["chrono-judge-filemap", "chrono-judge-routes"]);
    assert_eq!(
        selected.into_iter().collect::<Vec<_>>(),
        ["test:a", "test:replacement"]
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn reports_original_findings_and_transports_failures() {
    let finding = json!({"code":"E_FILEMAP","level":"error","message":"missing edge","delta_refs":["/request"],"causes":[]});
    let env = BTreeMap::from([("PATH".into(), "/fixed".into())]);
    let protocol = json!({"timeout_seconds":3,"stdout_limit_bytes":4096});
    for (response, error) in [
        (
            Ok((
                0,
                serde_json::to_vec(&json!({"tests":[],"retired_tests":[],"findings":[finding]}))
                    .unwrap(),
                vec![],
            )),
            "E_COMPOSE_SELECTION:",
        ),
        (
            Ok((2, vec![], b"E_GIT_FACTS: observation\n".to_vec())),
            "E_GIT_FACTS: observation",
        ),
        (
            Ok((
                0,
                br#"{"tests":[],"retired_tests":[],"findings":[{"level":"error"}]}"#.to_vec(),
                vec![],
            )),
            "invalid endpoint-tests response:",
        ),
        (Err("process timeout".into()), "process timeout"),
        (
            Ok((0, b"{}".to_vec(), vec![])),
            "invalid endpoint-tests response:",
        ),
    ] {
        let mut response = Some(response);
        let reason = selection::selected_tests(&json!({}), json!({}), &protocol, &env, |cmd, _| {
            assert_eq!(cmd.program, "chrono-judge-filemap");
            response.take().unwrap()
        })
        .unwrap_err();
        assert!(reason.starts_with(error), "{reason}");
        if error == "E_COMPOSE_SELECTION:" {
            let findings: Vec<Value> =
                serde_json::from_str(reason.strip_prefix("E_COMPOSE_SELECTION: ").unwrap())
                    .unwrap();
            assert_eq!(findings, [finding.clone()]);
        }
    }
    for (reply, reason) in [
        (
            Ok((2, vec![], b"E_REQUIRED_TEST_REMOVED: test:old\n".to_vec())),
            "E_REQUIRED_TEST_REMOVED: test:old",
        ),
        (
            Ok((2, vec![], vec![])),
            "chrono-judge-routes global-selection exited with 2",
        ),
        (Err("process timeout".into()), "process timeout"),
        (
            Ok((0, b"{}".to_vec(), vec![])),
            "invalid global-selection response:",
        ),
    ] {
        let mut reply = Some(reply);
        assert!(
            selection::selected_tests(&json!({}), json!({}), &protocol, &env, |cmd, _| {
                if cmd.program == "chrono-judge-filemap" {
                    Ok((
                        0,
                        br#"{"tests":[],"retired_tests":[],"findings":[]}"#.to_vec(),
                        vec![],
                    ))
                } else {
                    reply.take().unwrap()
                }
            })
            .unwrap_err()
            .starts_with(reason)
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn capture_reports_the_first_plan_error_and_ignores_unselected_aliases() {
    let entry = "config.json";
    let fixed = json!({
        "schema_version":5,"protocol":{"timeout_seconds":8,"stdout_limit_bytes":4096},
        "environment":{"inputs":[
            {"id":"tool","relative_to_tool":"compiler","location":"bin/tool"},
            {"id":"sys","system_alias":{},"location":"lib/system"},
            {"id":"sdk","sdk_alias":{},"location":"lib/sdk"}
        ]}
    });
    let all = BTreeSet::from(["sdk".to_owned(), "sys".to_owned(), "tool".to_owned()]);
    let check = |config: &Value, ids: &BTreeSet<String>, reply: &Value| {
        let endpoint = selection::Endpoint {
            values: BTreeMap::from([(entry.to_owned(), config.clone())]),
            effective_path: entry.into(),
            selection: None,
        };
        selection::capture_plan(
            entry,
            &endpoint,
            selection::CaptureScope::Required(ids),
            "/bin",
            &Default::default(),
            |cmd, request| {
                assert_eq!(cmd.program, "chrono-judge-registration");
                assert_eq!(cmd.args, ["capture-plan-v1"]);
                assert_eq!(cmd.env, BTreeMap::from([("PATH".into(), "/bin".into())]));
                let expected = json!({"config":entry, "documents":{(entry):config},
                    "required":ids,"unit":null,"inherited_environment":{}});
                assert_eq!(serde_json::from_slice::<Value>(request).unwrap(), expected);
                Ok((0, serde_json::to_vec(reply).unwrap(), vec![]))
            },
        )
        .err()
    };
    let mut reply = json!({"schema":"wrong","effective_config":"elsewhere","required":[]});
    assert_eq!(
        check(&fixed, &all, &reply).unwrap(),
        "E_INPUT_SNAPSHOT: capture plan differs from the fixed configuration selection"
    );
    reply["effective_config"] = json!(entry);
    assert_eq!(
        check(&fixed, &all, &reply).unwrap(),
        "E_INPUT_SCOPE: capture plan differs from the projected input IDs"
    );
    reply["required"] = json!(all);
    assert_eq!(
        check(&fixed, &all, &reply).unwrap(),
        "E_INPUT_SNAPSHOT: capture plan has the wrong snapshot schema"
    );
    reply["schema"] = json!("chrono-input-snapshot/v2");
    let mut unexpected = fixed.clone();
    unexpected["environment"]["inputs"][0]["length"] = json!(0);
    assert_eq!(
        check(&unexpected, &all, &reply).unwrap(),
        "E_INPUT_PATH: unexpected input identity for \"tool\""
    );
    assert_eq!(
        check(&fixed, &all, &reply).unwrap(),
        "E_INPUT_PATH: missing installed tool member mapping for tool"
    );
    let mut subset = all.clone();
    subset.remove("tool");
    reply["required"] = json!(subset);
    assert_eq!(
        check(&fixed, &subset, &reply).unwrap(),
        "E_INPUT_PATH: lib/sdk: missing registrar SDK alias observation (sdk)"
    );
    subset.remove("sdk");
    reply["required"] = json!(subset);
    assert_eq!(
        check(&fixed, &subset, &reply).unwrap(),
        "E_INPUT_PATH: lib/system: missing Linux alias observation (sys)"
    );
    subset.clear();
    reply["required"] = json!(subset);
    assert!(check(&fixed, &subset, &reply).is_none());
    subset.insert("unknown".into());
    assert_eq!(
        check(&fixed, &subset, &reply).unwrap(),
        "E_INPUT_SCOPE: unregistered projected input unknown"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn capture_requires_an_explicit_mapping_for_a_fixed_tool_member() {
    let entry = "config.json";
    let policy = json!({
        "schema_version": 4,
        "protocol": {"timeout_seconds": 8, "stdout_limit_bytes": 4096},
        "tools": [{"id":"verus","program":".chrono-harness/bin/verus"}],
        "environment":{"inputs":[{"id":"proof","relative_to_tool":"verus","location":"lib/vstd.vir",
            "presence":"present","sha256":"a".repeat(64)}]}
    });
    let verify = |fixed: Value, paths: Value| {
        let endpoint = selection::Endpoint {
            values: BTreeMap::from([(entry.to_owned(), fixed)]),
            effective_path: entry.into(),
            selection: None,
        };
        let reply = json!({"schema":"chrono-input-snapshot/v2","effective_config":entry,
            "selection":null,"required":["proof"],"installed_paths":paths});
        selection::capture_plan(
            entry,
            &endpoint,
            selection::CaptureScope::All,
            "/tools",
            &Default::default(),
            |_, _| Ok((0, serde_json::to_vec(&reply).unwrap(), vec![])),
        )
    };
    let valid = json!({"proof":"/packages/verus/lib/vstd.vir"});
    assert!(verify(policy.clone(), valid.clone()).is_ok());
    assert!(verify(policy.clone(), json!({})).is_err());
    assert!(verify(policy.clone(), json!({"proof":"/packages/verus/other"})).is_err());
    let mut unknown = policy.clone();
    unknown["environment"]["inputs"][0]["relative_to_tool"] = json!("missing");
    assert!(verify(unknown, valid.clone()).is_err());
    let mut parent = policy;
    parent["environment"]["inputs"][0]["location"] = json!("../lib/vstd.vir");
    assert!(verify(parent, valid).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn capture_binds_sdk_observation_to_the_fixed_input_and_platform() {
    let config = "config.json";
    let effective = "macos.json";
    let platform = format!("macos-{}", std::env::consts::ARCH);
    let selected = json!({"schema":"chrono-registry-selection/v1","path":config,
        "platform":platform,"config_path":effective});
    let alias = json!({"platform":platform, "sdk_root":"/SDKs/MacOSX26.5.sdk",
        "resolved":"/SDKs/MacOSX.sdk/lib.tbd",
        "links":[{"path":"/SDKs/MacOSX26.5.sdk","target":"MacOSX.sdk"}]});
    let sha256 = "a".repeat(64);
    let fixed = json!({"schema_version":4,
    "protocol":{"timeout_seconds":8,"stdout_limit_bytes":4096},
    "environment":{"values":{"SDKROOT":"/SDKs/MacOSX26.5.sdk"},"inputs":[{
        "id":"sdk","location":"/SDKs/MacOSX26.5.sdk/lib.tbd","presence":"present",
        "sha256":sha256,"sdk_alias":alias
    }]}});
    let reply = json!({"schema":"chrono-input-snapshot/v3","effective_config":effective,
        "selection":selected,"required":["sdk"],
        "sdk_aliases":{"sdk":{"alias":alias,"sha256":sha256,"length":7}}});
    let run = |fixed: Value, reply: &Value| {
        let documents = BTreeMap::from([(effective.into(), fixed)]);
        let endpoint = selection::Endpoint {
            values: documents.clone(),
            effective_path: effective.into(),
            selection: Some(selected.clone()),
        };
        selection::capture_plan(
            config,
            &endpoint,
            selection::CaptureScope::All,
            "/tools",
            &Default::default(),
            |cmd, request| {
                assert_eq!(cmd.program, "chrono-judge-registration");
                assert_eq!(cmd.args, ["capture-plan-v1"]);
                assert_eq!(cmd.env["PATH"], "/tools");
                let mut expected = json!({"config":config,"documents":documents,"unit":null});
                if documents[effective]["environment"]["inputs"][0]
                    .get("sdk_alias")
                    .is_some()
                {
                    expected["inherited_environment"] = json!({});
                }
                assert_eq!(serde_json::from_slice::<Value>(request).unwrap(), expected);
                Ok((0, serde_json::to_vec(reply).unwrap(), vec![]))
            },
        )
    };
    if !cfg!(target_os = "macos") {
        assert!(
            run(fixed, &reply)
                .err()
                .unwrap()
                .contains("SDK platform mismatch")
        );
        return;
    }
    assert!(run(fixed.clone(), &reply).is_ok());
    let mut portable = fixed.clone();
    let input = &mut portable["environment"]["inputs"][0];
    input["location"] = json!("MacOSX26.5.sdk/lib.tbd");
    input["sdk_alias"]["sdk_root"] = json!("MacOSX26.5.sdk");
    input["sdk_alias"]["resolved"] = json!("MacOSX.sdk/lib.tbd");
    input["sdk_alias"]["links"][0]["path"] = json!("MacOSX26.5.sdk");
    assert!(run(portable.clone(), &reply).is_ok());
    let mut earlier = portable.clone();
    let input = &mut earlier["environment"]["inputs"][0];
    input["location"] = json!("MacOSX15.5.sdk/lib.tbd");
    input["sdk_alias"]["sdk_root"] = json!("MacOSX15.5.sdk");
    input["sdk_alias"]["links"][0]["path"] = json!("MacOSX15.5.sdk");
    assert!(run(earlier.clone(), &reply).is_err());
    earlier["schema_version"] = json!(5);
    earlier["environment"]["inputs"][0]
        .as_object_mut()
        .unwrap()
        .remove("sha256");
    assert!(run(earlier.clone(), &reply).is_ok());
    let mut changed = reply.clone();
    changed["sdk_aliases"]["sdk"]["alias"]["links"][0]["target"] = json!("different.sdk");
    assert!(run(earlier, &changed).is_err());
    assert!(
        run(portable, &changed)
            .err()
            .unwrap()
            .contains("differs from the fixed declaration")
    );
    let mut missing = reply.clone();
    missing["sdk_aliases"] = json!({});
    assert!(
        run(fixed.clone(), &missing)
            .err()
            .unwrap()
            .contains("missing registrar")
    );
    let mut other = reply.clone();
    other["sdk_aliases"]["sdk"]["alias"]["resolved"] = json!("/alternate/lib.tbd");
    assert!(
        run(fixed.clone(), &other)
            .err()
            .unwrap()
            .contains("differs from the fixed declaration")
    );
    let mut wrong = fixed.clone();
    wrong["environment"]["inputs"][0]["sdk_alias"]["platform"] = json!("linux-x86_64");
    assert!(
        run(wrong, &reply)
            .err()
            .unwrap()
            .contains("SDK platform mismatch")
    );
    let mut undeclared = fixed;
    undeclared["environment"]["inputs"][0]
        .as_object_mut()
        .unwrap()
        .remove("sdk_alias");
    assert!(
        run(undeclared, &reply)
            .err()
            .unwrap()
            .contains("unexpected registrar")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn xcode_tool_capture_uses_the_checked_location_and_retained_environment() {
    let root = std::path::Path::new("/Developer/Toolchains/Fixture.xctoolchain/usr/bin");
    let tool = root.join("clang");
    let digest = selection::sha256(b"compiler");
    let platform = format!("macos-{}", std::env::consts::ARCH);
    let selected = json!({"schema":"chrono-registry-selection/v1","path":"entry.json",
        "platform":platform,"config_path":"mac.json"});
    let fixed = json!({"schema_version":4, "protocol":{"timeout_seconds":8,"stdout_limit_bytes":4096},
        "environment":{"inherit":[],"inputs":[{"id":"compiler","presence":"present","location":"clang",
            "xcrun_tool":true,"sha256":digest}]}});
    let endpoint = selection::Endpoint {
        values: BTreeMap::from([("mac.json".into(), fixed)]),
        effective_path: "mac.json".into(),
        selection: Some(selected.clone()),
    };
    let capture = |mapping: Value| {
        selection::capture_plan(
            "entry.json",
            &endpoint,
            selection::CaptureScope::All,
            "/tools",
            &Default::default(),
            |cmd, bytes| {
                assert_eq!(cmd.args, ["capture-plan-v1"]);
                let request: Value = serde_json::from_slice(bytes).unwrap();
                assert_eq!(request["inherited_environment"], json!({}));
                let reply = json!({"schema":"chrono-input-snapshot/v3","selection":selected,
                "effective_config":"mac.json","required":["compiler"],"installed_paths":mapping});
                Ok((0, serde_json::to_vec(&reply).unwrap(), vec![]))
            },
        )
    };
    assert!(
        capture(json!({}))
            .err()
            .unwrap()
            .contains("missing Xcode tool")
    );
    assert!(
        capture(json!({"compiler":root.join("ld")}))
            .err()
            .unwrap()
            .contains("invalid installed tool")
    );
    assert!(
        capture(json!({"compiler":root.join(".git/clang")}))
            .err()
            .unwrap()
            .contains("invalid installed tool")
    );
    if cfg!(target_os = "macos") {
        let result = capture(json!({"compiler":tool})).unwrap();
        assert_eq!(result.installed_paths["compiler"], tool);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn capture_uses_fixed_documents_and_checks_the_returned_selection() {
    let config = "config.json";
    let policy =
        json!({"schema_version":3, "protocol":{"timeout_seconds":8,"stdout_limit_bytes":4096}});
    let mut policy = policy;
    let image = ".chrono-harness/bin/chrono-ci";
    policy["tools"] = json!([{"id":"chrono-ci","program":image}]);
    policy["environment"] = json!({"inputs":[{"id":"ci-image","location":image,"presence":"present","sha256":"a".repeat(64)},{"id":"sdk","location":"sdk","presence":"present","sha256":"b".repeat(64)}]});
    let documents = BTreeMap::from([(config.to_owned(), policy)]);
    let expected = json!({"config":config,"documents":documents,"unit":"example"});
    let endpoint = selection::Endpoint {
        values: documents.clone(),
        effective_path: config.into(),
        selection: None,
    };
    let valid = json!({"schema":"chrono-input-snapshot/v2","effective_config":config,"selection":null,"required":["sdk"]});
    let run = |output: Value| {
        selection::capture_plan(
            config,
            &endpoint,
            selection::CaptureScope::Unit("example"),
            "/tools",
            &Default::default(),
            |cmd, input| {
                assert_eq!(cmd.program, "chrono-judge-registration");
                assert_eq!(cmd.args, ["capture-plan-v1"]);
                assert_eq!(cmd.env, BTreeMap::from([("PATH".into(), "/tools".into())]));
                assert_eq!((cmd.timeout_seconds, cmd.output_limit_bytes), (8, 4096));
                assert_eq!(serde_json::from_slice::<Value>(input).unwrap(), expected);
                Ok((0, serde_json::to_vec(&output).unwrap(), vec![]))
            },
        )
    };
    let plan = run(valid.clone()).unwrap();
    assert_eq!(plan.schema, "chrono-input-snapshot/v2");
    assert_eq!(plan.required.into_iter().collect::<Vec<_>>(), ["sdk"]);
    let mut image_reply = valid.clone();
    image_reply["required"] = json!(["ci-image"]);
    image_reply["installed_paths"] = json!({"ci-image":"/opt/tools/chrono-ci"});
    assert!(run(image_reply.clone()).is_ok());
    for (id, location) in [
        ("ci-image", "relative"),
        ("sdk", "/opt/tools/sdk"),
        ("ghost", "/opt/tools/ghost"),
    ] {
        let mut wrong = image_reply.clone();
        wrong["required"] = json!([id]);
        wrong["installed_paths"] = json!({(id):location});
        assert!(run(wrong).is_err());
    }
    let mut multiple = image_reply.clone();
    multiple["required"] = json!(["b", "a"]);
    multiple["installed_paths"] = json!({"b": "later", "a": "first"});
    assert_eq!(
        run(multiple.clone()).err().unwrap(),
        "E_INPUT_PATH: invalid installed tool mapping for a"
    );
    multiple["selection"] = json!({});
    assert!(
        run(multiple)
            .err()
            .unwrap()
            .contains("fixed configuration selection")
    );
    image_reply["required"] = json!([]);
    assert!(run(image_reply).is_err());
    for (field, other) in [
        ("effective_config", json!("other")),
        ("selection", json!({})),
    ] {
        let mut wrong = valid.clone();
        wrong[field] = other;
        assert!(
            run(wrong)
                .err()
                .unwrap()
                .contains("fixed configuration selection")
        );
    }
    let failure = selection::capture_plan(
        config,
        &endpoint,
        selection::CaptureScope::All,
        "/tools",
        &Default::default(),
        |_, input| {
            assert_eq!(
                serde_json::from_slice::<Value>(input).unwrap()["unit"],
                Value::Null
            );
            assert!(
                serde_json::from_slice::<Value>(input)
                    .unwrap()
                    .get("required")
                    .is_none()
            );
            Ok((2, vec![], b"E_UNIT_ASSIGNMENT: unknown\n".to_vec()))
        },
    );
    assert_eq!(failure.err().unwrap(), "E_UNIT_ASSIGNMENT: unknown");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compose_transports_both_originals_before_publishing_a_receipt() {
    use selection::{canonical, sha256};
    use std::{fs, path::Path};
    fn config() -> Value {
        json!({"schema_version":5,"protocol":{"timeout_seconds":8,"stdout_limit_bytes":4096},
            "environment":{"inherit":[],"values":{},"inputs":[{"id":"file","location":"tool","presence":"present"}]}})
    }
    fn git(cmd: &std::process::Command, query: Value) -> Result<Value, String> {
        assert_eq!(cmd.get_program(), "chrono-harness");
        assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["git-facts-v1"]);
        assert!(
            cmd.get_current_dir()
                .unwrap()
                .join("manifest.json")
                .is_file()
        );
        if query["mode"] == "config" {
            assert_eq!(query["config"], "cfg");
            return Ok(Value::Null);
        }
        assert_eq!(query["op"], "registry-snapshot");
        assert!(query["endpoint"] == "base" || query["endpoint"] == "candidate");
        Ok(json!({"values":{"cfg":config()},"effective_path":"cfg","selection":null}))
    }
    fn artifact(root: &Path, query: Value) -> Result<Value, String> {
        let path = query["original"]["path"].as_str().unwrap();
        assert_eq!(query["transport"], Value::Null);
        match query["operation"].as_str().unwrap() {
            "read-original" => {
                assert_eq!(path, "pair.json");
                Ok(json!(fs::read_to_string(root.join(path)).unwrap()))
            }
            "resolve-original" => {
                assert_eq!(path, ".chrono-harness/state/blob");
                assert_eq!(query["original"]["sha256"], sha256(b"original"));
                Ok(json!(path))
            }
            unknown => panic!("unexpected artifact operation {unknown}"),
        }
    }
    selection::ARTIFACT_REPLY.set(Some(artifact));
    selection::GIT_REPLY.set(Some(git));
    selection::TOOL_REPLY.set(Some(|_, spec, bytes| {
        assert_eq!(spec.program, "chrono-judge-registration");
        assert_eq!(spec.args, ["input-profile-v1"]);
        let req: Value = serde_json::from_slice(bytes).unwrap();
        assert_eq!(req["config"], config());
        let inspect = req["inspect_execution_units"].as_bool().unwrap();
        let reply =
            json!({"credential_environment":[],"has_execution_units":inspect.then_some(false)});
        Ok((0, serde_json::to_vec(&reply).unwrap(), vec![]))
    }));
    let base = "a".repeat(40);
    let candidate = "b".repeat(40);
    let digest = sha256(&canonical(&config()).unwrap());
    let source = ".chrono-harness/state/blob";
    let output = ".chrono-harness/state/result.json";
    let receipt = ".chrono-harness/state/receipt.json";
    for failure in ["", "pair", "blob", "missing"] {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
        fs::write(
            root.join(source),
            if failure == "blob" {
                "tampered"
            } else {
                "original"
            },
        )
        .unwrap();
        let snapshot = |oid: &str| {
            json!({"schema":"chrono-input-snapshot/v2","commit":oid,"config_path":"cfg",
            "config_digest":digest,"environment":{},"files":{"file":{"blob":source,"sha256":sha256(b"original"),"length":8}}})
        };
        let mut pair = json!({"base":snapshot(&base),"candidate":snapshot(&candidate)});
        if failure == "missing" {
            pair["candidate"]["files"] = json!({});
        }
        let bytes = serde_json::to_vec(&pair).unwrap();
        fs::write(root.join("pair.json"), &bytes).unwrap();
        let hash = if failure == "pair" {
            "0".repeat(64)
        } else {
            sha256(&bytes)
        };
        let manifest = json!({"schema":"chrono-input-composition/v1","sources":[{"pair":{"path":"pair.json","sha256":hash}}]});
        fs::write(
            root.join("manifest.json"),
            serde_json::to_vec(&manifest).unwrap(),
        )
        .unwrap();
        let result = chrono_inputs::compose(
            &root,
            "cfg",
            &base,
            &candidate,
            "manifest.json",
            output,
            receipt,
        );
        if !failure.is_empty() {
            let error = result.err().unwrap();
            let expected = match failure {
                "pair" => "E_COMPOSE_ORIGINAL: pair digest differs",
                "missing" => "E_COMPOSE_COVERAGE: candidate missing input file",
                _ => "E_COMPOSE_BLOB: original identity differs",
            };
            assert_eq!(error, expected, "{failure}");
            assert!(!root.join(output).exists() && !root.join(receipt).exists());
            continue;
        }
        let result = result.unwrap();
        let saved: Value = serde_json::from_slice(&fs::read(root.join(output)).unwrap()).unwrap();
        assert_eq!(*result, saved);
        for name in ["base", "candidate"] {
            assert_eq!(saved[name]["commit"], pair[name]["commit"]);
            let imported = saved[name]["files"]["file"]["blob"].as_str().unwrap();
            assert_ne!(imported, source);
            assert_eq!(fs::read(root.join(imported)).unwrap(), b"original");
        }
        let receipt_value: Value =
            serde_json::from_slice(&fs::read(root.join(receipt)).unwrap()).unwrap();
        assert_eq!(receipt_value["output"]["path"], output);
        assert_eq!(
            receipt_value["output"]["sha256"],
            sha256(&canonical(&saved).unwrap())
        );
        assert_eq!(receipt_value["completeness_proven"], false);
        let original = receipt_value["originals"][0]["retained"]["path"]
            .as_str()
            .unwrap();
        assert_eq!(fs::read(root.join(original)).unwrap(), bytes);
    }
    selection::ARTIFACT_REPLY.set(None);
    selection::GIT_REPLY.set(None);
    selection::TOOL_REPLY.set(None);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn public_capture_projects_only_the_selected_endpoint_and_stops_on_rejection() {
    use std::{cell::RefCell, path::Path};
    thread_local! {
        static TRACE: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
        static FAIL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }
    fn record(op: &str) {
        TRACE.with_borrow_mut(|trace| trace.push(op.to_owned()));
    }
    fn git(cmd: &std::process::Command, request: Value) -> Result<Value, String> {
        assert_eq!(cmd.get_program(), "chrono-harness");
        assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["git-facts-v1"]);
        let root = cmd.get_current_dir().unwrap();
        assert!(root.join("old").is_file() && root.join("new").is_file());
        if request.get("mode").is_some() {
            assert_eq!(request["mode"], "config");
            assert_eq!(request["config"], "cfg");
            assert_eq!(request["candidate"], "b".repeat(40));
            assert!(request["base"] == "a".repeat(40) || request["base"] == "b".repeat(40));
            record("config");
            return Ok(Value::Null);
        }
        let name = match request["endpoint"].as_str() {
            Some("base") => "old",
            Some("candidate") => "new",
            _ => panic!("unexpected request {request}"),
        };
        record(&format!("{}:{name}", request["op"].as_str().unwrap()));
        Ok(json!({"values":{"cfg":{"schema_version":5,
            "protocol":{"timeout_seconds":8,"stdout_limit_bytes":4096},
            "environment":{"inherit":[],"inputs":[{"id":name,"location":name,"presence":"present"}]}}},
            "effective_path":"cfg","selection":null}))
    }
    fn tool(
        root: &Path,
        cmd: &selection::CommandSpec,
        input: &[u8],
    ) -> Result<(i32, Vec<u8>, Vec<u8>), String> {
        assert!(root.join("new").is_file());
        assert_eq!((cmd.timeout_seconds, cmd.output_limit_bytes), (8, 4096));
        assert_eq!(
            cmd.env,
            BTreeMap::from([("PATH".to_string(), std::env::var("PATH").unwrap())])
        );
        let request: Value = serde_json::from_slice(input).unwrap();
        assert_eq!(cmd.args.len(), 1);
        let op = cmd.args[0].as_str();
        record(op);
        let reply = match (cmd.program.as_str(), op) {
            ("chrono-judge-registration", "input-profile-v1") => {
                let inspect = request["inspect_execution_units"].as_bool().unwrap();
                if inspect {
                    assert_eq!(request["config"]["environment"]["inputs"][0]["id"], "new");
                }
                json!({"credential_environment":[],"has_execution_units":inspect.then_some(true)})
            }
            ("chrono-judge-filemap", "endpoint-tests") => {
                assert_eq!(
                    request,
                    json!({"config":"cfg","base":"a".repeat(40),"candidate":"b".repeat(40)})
                );
                json!({"tests":[],"retired_tests":[],"findings":[]})
            }
            ("chrono-judge-routes", "global-selection") => {
                assert_eq!(
                    request["base"]["cfg"]["environment"]["inputs"][0]["id"],
                    "old"
                );
                assert_eq!(
                    request["candidate"]["cfg"]["environment"]["inputs"][0]["id"],
                    "new"
                );
                json!([])
            }
            ("chrono-judge-registration", "collection-inputs-v1") => {
                assert_eq!(request["selected"], json!([]));
                assert!(request.get("unit").is_none());
                if FAIL.get() {
                    return Ok((2, vec![], b"projection rejected\n".to_vec()));
                }
                json!({"base":["old"],"candidate":["new"]})
            }
            ("chrono-judge-registration", "capture-plan-v1") => {
                let id = &request["documents"]["cfg"]["environment"]["inputs"][0]["id"];
                assert_eq!(request["unit"], Value::Null);
                if let Some(projected) = request.get("required") {
                    assert_eq!(*projected, json!([id]));
                }
                json!({"schema":"chrono-input-snapshot/v2","selection":null,"effective_config":"cfg","required":[id]})
            }
            _ => panic!("unexpected command {} {op}", cmd.program),
        };
        Ok((0, serde_json::to_vec(&reply).unwrap(), vec![]))
    }
    selection::GIT_REPLY.set(Some(git));
    selection::TOOL_REPLY.set(Some(tool));
    let base = "a".repeat(40);
    let candidate = "b".repeat(40);
    for (live, commit, name, fail) in [
        (true, &candidate, "new", false),
        (false, &base, "old", false),
        (false, &candidate, "new", false),
        (false, &base, "old", true),
    ] {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        for id in ["old", "new"] {
            std::fs::write(root.join(id), id).unwrap();
        }
        FAIL.set(fail);
        let path = ".chrono-harness/state/input.json";
        let result = if live {
            chrono_inputs::capture(&root, "cfg", commit, path)
        } else {
            chrono_inputs::capture_delta(&root, "cfg", &base, &candidate, commit, path)
        };
        let mut expected = vec!["config"];
        if live {
            expected.push("checked-out-snapshot:new");
        } else {
            if name == "old" {
                expected.extend(["checked-out-snapshot:old", "registry-snapshot:new"]);
            } else {
                expected.extend(["registry-snapshot:old", "checked-out-snapshot:new"]);
            }
            expected.extend([
                "input-profile-v1",
                "endpoint-tests",
                "global-selection",
                "collection-inputs-v1",
            ]);
        }
        if fail {
            assert_eq!(result.err().unwrap(), "projection rejected");
            assert!(!root.join(path).exists());
        } else {
            let result = result.unwrap();
            assert_eq!(result["commit"], *commit);
            assert_eq!(result["files"].as_object().unwrap().len(), 1);
            assert_eq!(
                result["files"][name]["sha256"],
                selection::sha256(name.as_bytes())
            );
            let saved: Value =
                serde_json::from_slice(&std::fs::read(root.join(path)).unwrap()).unwrap();
            assert_eq!(saved, *result);
            expected.extend(["input-profile-v1", "capture-plan-v1"]);
        }
        assert_eq!(TRACE.take(), expected);
    }
    selection::GIT_REPLY.set(None);
    selection::TOOL_REPLY.set(None);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn separate_base_uses_candidate_documents_but_only_reads_base_inputs() {
    use std::{cell::RefCell, fs, path::Path};
    thread_local! {
        static TRACE: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    }
    fn record(op: &str) {
        TRACE.with_borrow_mut(|trace| trace.push(op.to_owned()));
    }
    fn git(cmd: &std::process::Command, query: Value) -> Result<Value, String> {
        assert_eq!(cmd.get_program(), "chrono-harness");
        assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["git-facts-v1"]);
        let root = cmd.get_current_dir().unwrap();
        let base = "a".repeat(40);
        if root.ends_with("base") {
            if query.get("mode").is_some() {
                assert_eq!(
                    query,
                    json!({"mode":"scoped","config":null,"candidate":base})
                );
                record("scoped");
                return Ok(Value::Null);
            }
            if query == json!({"op":"checkout-root"}) {
                record("checkout-root");
                return Ok(json!(root));
            }
            assert_eq!(query, json!({"op":"head"}));
            record("head");
            return Ok(json!(format!("{base}\n")));
        }
        assert!(root.ends_with("candidate"));
        if query.get("mode").is_some() {
            assert_eq!(
                query,
                json!({"mode":"config","config":"cfg","base":base,"candidate":"b".repeat(40)})
            );
            record("config");
            return Ok(Value::Null);
        }
        let name = if query == json!({"op":"registry-snapshot","endpoint":"base"}) {
            record("registry");
            "old"
        } else {
            assert_eq!(
                query,
                json!({"op":"checked-out-snapshot","endpoint":"candidate"})
            );
            record("checkout");
            "new"
        };
        let config = json!({"schema_version":5,
            "protocol":{"timeout_seconds":8,"stdout_limit_bytes":4096},
            "environment":{"inherit":[],"inputs":[{"id":name,"location":name,"presence":"present"}]}});
        Ok(
            json!({"values":{"cfg":config},"effective_path":"cfg","selection":null,
            "originals":{"cfg":config.to_string()}}),
        )
    }
    fn tool(
        root: &Path,
        cmd: &selection::CommandSpec,
        bytes: &[u8],
    ) -> Result<(i32, Vec<u8>, Vec<u8>), String> {
        let req: Value = serde_json::from_slice(bytes).unwrap();
        let [op] = cmd.args.as_slice() else {
            panic!("unexpected arguments")
        };
        record(op);
        let on_base = root.ends_with("base");
        assert!(on_base || root.ends_with("candidate"));
        let response = match (cmd.program.as_str(), op.as_str()) {
            ("chrono-judge-registration", "input-profile-v1") => {
                let inspect = req["inspect_execution_units"].as_bool().unwrap();
                assert_eq!(inspect, !on_base);
                assert_eq!(
                    req["config"]["environment"]["inputs"][0]["id"],
                    if on_base { "old" } else { "new" }
                );
                json!({"credential_environment":[],"has_execution_units":inspect.then_some(true)})
            }
            ("chrono-judge-filemap", "endpoint-tests") if !on_base => {
                json!({"tests":[],"retired_tests":[],"findings":[]})
            }
            ("chrono-judge-routes", "global-selection") if !on_base => json!([]),
            ("chrono-judge-registration", "collection-inputs-v1") if !on_base => {
                json!({"base":["old"],"candidate":["new"]})
            }
            ("chrono-judge-registration", "capture-plan-v1") if on_base => {
                assert_eq!(req["baseline"], true);
                assert_eq!(
                    req["endpoint"],
                    json!({"base":"a".repeat(40),"candidate":"b".repeat(40),"commit":"a".repeat(40)})
                );
                assert_eq!(
                    req["documents"]["cfg"]["environment"]["inputs"][0]["id"],
                    "old"
                );
                if let Some(required) = req.get("required") {
                    assert_eq!(*required, json!(["old"]));
                }
                json!({"schema":"chrono-input-snapshot/v2","selection":null,"effective_config":"cfg","required":["old"]})
            }
            _ => panic!("unexpected command {} {op} in {root:?}", cmd.program),
        };
        Ok((0, serde_json::to_vec(&response).unwrap(), vec![]))
    }
    selection::GIT_REPLY.set(Some(git));
    selection::TOOL_REPLY.set(Some(tool));
    let temp = tempfile::tempdir().unwrap();
    let cwd = temp.path().canonicalize().unwrap();
    let base = cwd.join("base");
    let candidate = cwd.join("candidate");
    fs::create_dir(&base).unwrap();
    fs::create_dir(&candidate).unwrap();
    fs::write(base.join("old"), b"original").unwrap();
    fs::write(candidate.join("old"), b"wrong checkout").unwrap();
    let config = json!({"schema_version":5,
        "protocol":{"timeout_seconds":8,"stdout_limit_bytes":4096},
        "environment":{"inherit":[],"inputs":[{"id":"old","location":"old","presence":"present"}]}});
    for op in ["capture", "capture-delta"] {
        for (case, active, error) in [
            (
                "relative",
                Path::new("candidate"),
                "E_INPUT_SCOPE: absolute candidate root required",
            ),
            (
                "same",
                base.as_path(),
                "E_INPUT_SCOPE: separate base checkout required",
            ),
            (
                "changed",
                candidate.as_path(),
                "E_INPUT_SCOPE: base file differs: cfg",
            ),
            ("valid", candidate.as_path(), ""),
        ] {
            let output = format!(".chrono-harness/state/{op}-{case}.json");
            let args = [
                op,
                "--host-root",
                "base",
                "--config",
                "cfg",
                "--base",
                &"a".repeat(40),
                "--candidate",
                &"b".repeat(40),
                "--commit",
                &"a".repeat(40),
                "--candidate-root",
                active.to_str().unwrap(),
                "--output",
                &output,
            ]
            .map(str::to_owned);
            fs::write(
                base.join("cfg"),
                if case == "changed" {
                    "{}".to_owned()
                } else {
                    config.to_string()
                },
            )
            .unwrap();
            let result = chrono_inputs::run(&cwd, &args);
            assert!(!candidate.join(&output).exists());
            let mut expected = Vec::new();
            if active == candidate {
                expected.extend(["scoped", "checkout-root", "head", "config", "registry"]);
            }
            if error.is_empty() {
                result.unwrap();
                expected.push("checkout");
                if op == "capture-delta" {
                    expected.extend([
                        "input-profile-v1",
                        "endpoint-tests",
                        "global-selection",
                        "collection-inputs-v1",
                    ]);
                }
                expected.extend(["input-profile-v1", "capture-plan-v1"]);
                let saved: Value =
                    serde_json::from_slice(&fs::read(base.join(&output)).unwrap()).unwrap();
                assert_eq!(saved["commit"], "a".repeat(40));
                assert_eq!(saved["files"].as_object().unwrap().len(), 1);
                assert_eq!(
                    saved["files"]["old"]["sha256"],
                    selection::sha256(b"original")
                );
            } else {
                assert_eq!(result.unwrap_err(), error);
                assert!(!base.join(&output).exists());
            }
            assert_eq!(TRACE.take(), expected);
        }
    }
    selection::GIT_REPLY.set(None);
    selection::TOOL_REPLY.set(None);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn fixed_checkout_keeps_the_required_inputs_on_the_matching_endpoint() {
    use chrono_inputs::composition::CompositionEndpoint::{Base, Candidate};
    let documents = ["old.json", "new.json"];
    let old = ["compiler"];
    let new = ["installer"];
    for (endpoint, operations, expected) in [
        (
            Base,
            ["checked-out-snapshot", "registry-snapshot"],
            ("old.json", &old),
        ),
        (
            Candidate,
            ["registry-snapshot", "checked-out-snapshot"],
            ("new.json", &new),
        ),
    ] {
        let [first, second] = selection::checkout_views(endpoint);
        assert_eq!(first.request().0, operations[0]);
        assert!(matches!(first.request().1, Base));
        assert_eq!(second.request().0, operations[1]);
        assert!(matches!(second.request().1, Candidate));
        let (doc, need) = selection::required_inputs(endpoint, &documents, &old, &new);
        assert_eq!((*doc, need), expected);
    }
    let temp = tempfile::tempdir().unwrap();
    let rejected = chrono_inputs::capture_delta(
        temp.path(),
        "config",
        &"a".repeat(40),
        &"b".repeat(40),
        &"c".repeat(40),
        "output",
    );
    assert_eq!(
        rejected.err().unwrap(),
        "E_INPUT_SCOPE: capture commit is outside the fixed DELTA"
    );
    assert!(temp.path().read_dir().unwrap().next().is_none());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn no_unit_collection_projects_both_endpoints_and_preserves_query_failures() {
    let commits = json!({"config":"config.json","base":"fixed-base","candidate":"fixed-candidate"});
    let registries =
        json!({"config":"config.json","base":{"base.json":{}},"candidate":{"candidate.json":{}}});
    let protocol = json!({"timeout_seconds":8,"stdout_limit_bytes":4096});
    let path = BTreeMap::from([("PATH".into(), "/tools".into())]);
    use selection::DeltaScope;
    assert_eq!(
        DeltaScope::from_options(None, Some("book")).unwrap(),
        DeltaScope::Unit("book")
    );
    assert!(DeltaScope::from_options(Some("collection"), Some("book")).is_err());
    assert!(DeltaScope::from_options(None, Some("")).is_err());
    for (scope, tests, status, response, diagnostic, error) in [
        (
            DeltaScope::Detector,
            json!([]),
            0,
            json!({"base":["old-tool"],"candidate":["new-tool"]}),
            "",
            None,
        ),
        (
            DeltaScope::Collection,
            json!(["test:setup"]),
            0,
            json!({"base":["old-tool"],"candidate":["new-tool"]}),
            "",
            None,
        ),
        (
            DeltaScope::Detector,
            json!(["test:setup"]),
            0,
            Value::Null,
            "",
            Some("E_INPUT_SCOPE: selected tests require unit originals"),
        ),
        (
            DeltaScope::Detector,
            json!([]),
            2,
            Value::Null,
            "E_REFERENCE: unknown input\n",
            Some("E_REFERENCE: unknown input"),
        ),
        (
            DeltaScope::Detector,
            json!([]),
            0,
            json!({"candidate":[]}),
            "",
            Some("invalid collection-inputs-v1 response:"),
        ),
        (
            DeltaScope::Unit("book"),
            json!(["test:setup"]),
            0,
            json!({"base":["old-tool"],"candidate":["new-tool"]}),
            "",
            None,
        ),
        (
            DeltaScope::Unit("unknown"),
            json!([]),
            2,
            Value::Null,
            "unknown execution unit",
            Some("unknown execution unit"),
        ),
    ] {
        let mut operations = Vec::new();
        let result = selection::collection_inputs(
            &commits,
            registries.clone(),
            &protocol,
            &path,
            scope,
            |cmd, input| {
                let request: Value = serde_json::from_slice(input).unwrap();
                let operation = cmd.args[0].as_str();
                operations.push(operation.to_owned());
                let reply = match operation {
                    "endpoint-tests" => {
                        assert_eq!(request, commits);
                        json!({"tests":[],"retired_tests":["test:past"],"findings":[]})
                    }
                    "global-selection" => {
                        assert_eq!(request["retired_tests"], json!(["test:past"]));
                        tests.clone()
                    }
                    "collection-inputs-v1" => {
                        let mut expected = registries.clone();
                        expected["selected"] = tests.clone();
                        if let DeltaScope::Unit(unit) = scope {
                            expected["unit"] = json!(unit);
                        }
                        assert_eq!(request, expected);
                        assert_eq!(cmd.env, path);
                        return Ok((
                            status,
                            serde_json::to_vec(&response).unwrap(),
                            diagnostic.as_bytes().to_vec(),
                        ));
                    }
                    _ => panic!("unexpected query {operation}"),
                };
                Ok((0, serde_json::to_vec(&reply).unwrap(), vec![]))
            },
        );
        assert_eq!(operations[..2], ["endpoint-tests", "global-selection"]);
        assert_eq!(
            operations.len(),
            if scope == DeltaScope::Detector && tests != json!([]) {
                2
            } else {
                3
            }
        );
        match error {
            Some(error) => assert!(result.err().unwrap().starts_with(error)),
            None => {
                let result = result.unwrap();
                assert_eq!(result.base, BTreeSet::from(["old-tool".into()]));
                assert_eq!(result.candidate, BTreeSet::from(["new-tool".into()]));
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn composition_hands_off_the_same_pair_only_after_retaining_the_receipt() {
    use chrono_inputs::composition::deliver_composition;
    use std::cell::RefCell;
    let order = ["write", "blobs", "receipt", "retain", "handoff"];
    for stop in 0..=order.len() {
        let events = RefCell::new(Vec::new());
        let step = |name: &'static str| {
            events.borrow_mut().push(name);
            if order.get(stop) == Some(&name) {
                Err(name.to_string())
            } else {
                Ok(())
            }
        };
        let result = deliver_composition(
            ["old", "new"],
            |pair| {
                assert_eq!(pair, &["old", "new"]);
                step("write")
            },
            |pair| {
                assert_eq!(pair, &["old", "new"]);
                step("blobs")
            },
            |pair| {
                assert_eq!(pair, &["old", "new"]);
                step("receipt")?;
                Ok("original")
            },
            |file| {
                assert_eq!(file, "original");
                step("retain")
            },
            |pair| {
                step("handoff")?;
                Ok(pair)
            },
        );
        assert_eq!(events.into_inner(), order[..(stop + 1).min(order.len())]);
        match order.get(stop) {
            Some(error) => assert_eq!(result.unwrap_err(), *error),
            None => assert_eq!(result.unwrap(), ["old", "new"]),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn composition_retains_then_bounds_then_decodes_the_manifest() {
    use std::fs;
    let host = tempfile::tempdir().unwrap();
    let root = host.path();
    let name = ".chrono-harness/state/manifest.json";
    let path = root.join(name);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), b"{}").unwrap();
    let read = || {
        selection::read_composition_manifest(root, name, |_, request| {
            assert_eq!(
                request,
                json!({"operation":"retain-read","path":".chrono-harness/state/manifest.json"})
            );
            Ok(Value::Null)
        })
    };
    let refused = selection::read_composition_manifest(root, name, |_, _| Err("unretained".into()));
    assert_eq!(refused.err().unwrap(), "unretained");
    fs::File::create(&path)
        .unwrap()
        .set_len(64 * 1024 * 1024 + 1)
        .unwrap();
    assert_eq!(
        read().err().unwrap(),
        "E_COMPOSE_BOUND: JSON original exceeds bound"
    );
    fs::write(
        &path,
        br#"{"schema":"chrono-input-composition/v1","sources":[]}"#,
    )
    .unwrap();
    assert_eq!(read().err().unwrap(), "E_COMPOSE_MANIFEST: schema/count");
    let raw = br#"{"schema":"chrono-input-composition/v1","sources":[{"pair":{"path":"source","sha256":"fixed"}}]}"#;
    fs::write(&path, raw).unwrap();
    let (bytes, manifest) = read().unwrap();
    assert_eq!(bytes, raw);
    assert_eq!(manifest.sources.len(), 1);
    assert_eq!(manifest.sources[0].pair.path, "source");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn composition_projects_each_endpoint_and_retains_the_full_original() {
    use chrono_inputs::composition::{Source, import_test_pair};
    use std::fs;

    let host = tempfile::tempdir().unwrap();
    let root = host.path().canonicalize().unwrap();
    let state = root.join(".chrono-harness/state");
    fs::create_dir_all(&state).unwrap();
    fs::write(state.join("active"), b"active").unwrap();
    fs::write(state.join("retired"), b"captured").unwrap();
    let base = "a".repeat(40);
    let candidate = "b".repeat(40);
    let config = ".chrono-harness/config.json";
    let old = json!({"schema_version":4,"environment":{"inherit":["GITHUB_JOB"],"values":{},"inputs":[
        {"id":"active","presence":"present","sha256":selection::sha256(b"active")},
        {"id":"uv","presence":"present","sha256":selection::sha256(b"declared")}
    ]}});
    let new = json!({"schema_version":5,"environment":{"inherit":["GITHUB_JOB"],"values":{},"inputs":[
        {"id":"active","presence":"present","location":"bin/active"},
        {"id":"uv","presence":"absent"}
    ]}});
    let blob = |name: &str, bytes: &[u8]| {
        json!({
            "blob":format!(".chrono-harness/state/{name}"),
            "sha256":selection::sha256(bytes), "length":bytes.len(),
        })
    };
    let snapshot = |commit: &str, registered: &Value, files: Value| {
        json!({
            "schema":"chrono-input-snapshot/v2","commit":commit,"config_path":config,
            "config_digest":selection::sha256(&selection::canonical(registered).unwrap()),
            "environment":{"GITHUB_JOB":"unit"},"files":files,
        })
    };
    let original = json!({
        "base":snapshot(&base, &old, json!({"active":blob("active", b"active"),"uv":blob("retired", b"captured")})),
        "candidate":snapshot(&candidate, &new, json!({"active":blob("retired", b"captured"),"uv":{"absent":true}})),
    });
    let base_required = BTreeSet::from(["active".into()]);
    let candidate_required = BTreeSet::from(["active".into(), "uv".into()]);
    let run = |pair: &Value, base_required: &BTreeSet<String>| {
        let raw = serde_json::to_vec(pair).unwrap();
        let digest = selection::sha256(&raw);
        fs::write(state.join("source.json"), &raw).unwrap();
        let source: Source = serde_json::from_value(json!({
            "pair":{"path":".chrono-harness/state/source.json","sha256":digest}
        }))
        .unwrap();
        import_test_pair(
            &root,
            &source,
            config,
            [&base, &candidate],
            [&old, &new],
            [base_required, &candidate_required],
            |host, request| match request["operation"].as_str().unwrap() {
                "read-original" => {
                    assert_eq!(
                        request["original"]["path"],
                        ".chrono-harness/state/source.json"
                    );
                    Ok(json!(
                        fs::read_to_string(host.join(".chrono-harness/state/source.json")).unwrap()
                    ))
                }
                "resolve-original" => Ok(request["original"]["path"].clone()),
                other => panic!("unexpected operation {other}"),
            },
        )
    };

    let (pair, provenance) = run(&original, &base_required).unwrap();
    assert!(pair["base"]["files"].get("uv").is_none());
    assert_eq!(
        pair["base"]["files"]["active"]["sha256"],
        selection::sha256(b"active")
    );
    assert_eq!(pair["candidate"]["files"]["uv"], json!({"absent":true}));
    assert_eq!(
        pair["candidate"]["files"]["active"]["sha256"],
        selection::sha256(b"captured")
    );
    assert_eq!(pair["base"]["environment"], original["base"]["environment"]);
    let retained = fs::read(root.join(provenance["retained"]["path"].as_str().unwrap())).unwrap();
    assert_eq!(retained, serde_json::to_vec(&original).unwrap());
    assert_eq!(
        provenance["retained"]["sha256"],
        selection::sha256(&retained)
    );

    for (endpoint, other) in [("base", "candidate"), ("candidate", "base")] {
        let (single, evidence) = run(&original[endpoint], &base_required).unwrap();
        assert_eq!(single[endpoint], pair[endpoint]);
        assert!(single.get(other).is_none());
        assert_eq!(
            fs::read(root.join(evidence["retained"]["path"].as_str().unwrap())).unwrap(),
            serde_json::to_vec(&original[endpoint]).unwrap()
        );
    }
    let mut extra = original.clone();
    extra["third"] = Value::Null;
    assert_eq!(
        run(&extra, &base_required).unwrap_err(),
        "E_COMPOSE_PAIR: exact endpoints required"
    );
    let mut outside = original["base"].clone();
    outside["commit"] = json!("c".repeat(40));
    assert_eq!(
        run(&outside, &base_required).unwrap_err(),
        "E_COMPOSE_HEADER: snapshot outside fixed endpoints"
    );
    outside["environment"] = Value::Null;
    assert_eq!(
        run(&outside, &base_required).unwrap_err(),
        "E_INPUT_SNAPSHOT: invalid environment"
    );
    let wrong: Source = serde_json::from_value(json!({
        "pair":{"path":".chrono-harness/state/source.json","sha256":selection::sha256(b"other")}
    }))
    .unwrap();
    assert_eq!(
        import_test_pair(
            &root,
            &wrong,
            config,
            [&base, &candidate],
            [&old, &new],
            [&base_required, &candidate_required],
            |_, request| {
                assert_eq!(request["operation"], "read-original");
                Ok(json!("not JSON"))
            },
        )
        .unwrap_err(),
        "E_COMPOSE_ORIGINAL: pair digest differs"
    );

    let mut invalid = original.clone();
    invalid["base"]["files"]["unknown"] = json!({"absent":true});
    assert_eq!(
        run(&invalid, &base_required).unwrap_err(),
        "E_COMPOSE_INPUT: base unregistered unknown"
    );
    assert_eq!(
        run(&original, &BTreeSet::from(["active".into(), "uv".into()])).unwrap_err(),
        "E_COMPOSE_INPUT: base digest/presence mismatch uv"
    );
    invalid = original.clone();
    invalid["base"]["environment"] = json!({});
    assert_eq!(
        run(&invalid, &base_required).unwrap_err(),
        "missing retained environment variable GITHUB_JOB"
    );
    invalid = original.clone();
    invalid["candidate"]["config_digest"] = original["base"]["config_digest"].clone();
    assert!(
        run(&invalid, &base_required)
            .unwrap_err()
            .starts_with("E_COMPOSE_HEADER: candidate")
    );
    fs::write(state.join("retired"), b"altered!").unwrap();
    assert_eq!(
        run(&original, &base_required).unwrap_err(),
        "E_COMPOSE_BLOB: original identity differs"
    );
    fs::write(state.join("retired"), b"captured").unwrap();
    fs::write(state.join("active"), b"damaged").unwrap();
    assert_eq!(
        run(&original, &base_required).unwrap_err(),
        "E_COMPOSE_BLOB: original identity differs"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn local_stage_reserves_before_streaming_and_retains_failed_operations() {
    use std::os::unix::fs::MetadataExt;
    let host = tempfile::tempdir().unwrap();
    let directory = host.path().join(".chrono-harness/state/inputs/staging");
    let failure = selection::with_local_stage(host.path(), u64::MAX, |_| {
        panic!("unrepresentable request reached the writer")
    })
    .unwrap_err();
    assert!(failure.contains("reserve"), "{failure}");
    assert_eq!(directory.read_dir().unwrap().count(), 1);
    let full = std::io::Error::from_raw_os_error(libc::ENOSPC);
    let expected = format!("reserve 8 bytes for local input: {full}");
    selection::RESERVE_ERROR.set(Some(full));
    let failure =
        selection::with_local_stage(host.path(), 8, |_| panic!("full disk reached the writer"))
            .unwrap_err();
    assert!(failure.contains(&expected), "{failure}");
    assert_eq!(directory.read_dir().unwrap().count(), 2);

    for size in [0, 65_537] {
        let bytes = vec![0xa5; size];
        selection::with_local_stage(host.path(), size as u64, |output| {
            let stage = directory
                .read_dir()
                .unwrap()
                .filter_map(|entry| {
                    let dir = entry.unwrap().path();
                    let handle = std::fs::File::open(&dir).unwrap();
                    if handle.try_lock().is_ok() {
                        return None;
                    }
                    dir.read_dir()
                        .unwrap()
                        .map(Result::unwrap)
                        .find(|entry| entry.path().extension().is_some_and(|s| s == "bytes"))
                })
                .next()
                .unwrap();
            let metadata = stage.metadata().unwrap();
            assert_eq!(metadata.len(), 0);
            assert!(metadata.blocks() * 512 >= size as u64);
            let result = selection::copy_hashed(bytes.as_slice(), &mut *output)?;
            output.flush().map_err(|e| e.to_string())?;
            Ok(result)
        })
        .unwrap();
        assert_eq!(directory.read_dir().unwrap().count(), 2);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn staging_stream_warns_in_order_and_continues_after_each_failure() {
    use std::cell::RefCell;
    let trace = RefCell::new(Vec::new());
    let mut entries = [
        Err("missing"),
        Ok("stale"),
        Err("unreadable"),
        Ok("locked"),
        Ok("valid"),
    ]
    .into_iter();
    chrono_inputs::test_support::recover_entries(
        &mut entries,
        |entry| {
            trace.borrow_mut().push(("attempt", entry));
            match entry {
                "stale" => Err("missing"),
                "locked" => Err("denied"),
                "valid" => Ok(()),
                _ => panic!("unexpected entry"),
            }
        },
        |error| *error == "missing",
        |error| trace.borrow_mut().push(("warn", error)),
    );
    assert_eq!(entries.len(), 0);
    assert_eq!(
        trace.into_inner(),
        [
            ("attempt", "stale"),
            ("warn", "unreadable"),
            ("attempt", "locked"),
            ("warn", "denied"),
            ("attempt", "valid"),
        ]
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn active_and_interrupted_input_directories_have_independent_lifetimes() {
    use std::{
        fs,
        os::unix::fs::symlink,
        time::{Duration, SystemTime},
    };
    let host = tempfile::tempdir().unwrap();
    let root = host.path().join(".chrono-harness/state/inputs/staging");
    let expire = |dir: &std::path::Path| {
        fs::File::open(dir)
            .unwrap()
            .set_modified(SystemTime::now() - Duration::from_secs(90_000))
            .unwrap();
    };
    let write = || {
        selection::with_local_stage(host.path(), 1, |w| selection::copy_hashed(&b"x"[..], w))
            .unwrap()
    };
    let error = selection::with_local_stage(host.path(), 2, |out| {
        out.write_all(b"a").unwrap();
        let active = root.read_dir().unwrap().next().unwrap().unwrap().path();
        for i in 0..1024 {
            fs::File::create_new(active.join(format!("part-{i}"))).unwrap();
        }
        assert_eq!(active.read_dir().unwrap().count(), 1026);
        expire(&active);
        write();
        assert!(active.is_dir());
        Err("interrupted stream".into())
    })
    .unwrap_err();
    assert!(error.contains("interrupted stream"));
    let failed = root.read_dir().unwrap().next().unwrap().unwrap().path();
    write();
    assert!(
        failed
            .read_dir()
            .unwrap()
            .map(Result::unwrap)
            .any(|entry| fs::read(entry.path()).unwrap() == b"a")
    );
    let outside = host.path().join("outside");
    fs::create_dir(&outside).unwrap();
    fs::write(outside.join("only-copy"), b"keep").unwrap();
    symlink(&outside, failed.join("link")).unwrap();
    let unknown = root.join("operation-aaaaaaaaaaaaaaaa");
    fs::create_dir(&unknown).unwrap();
    fs::write(unknown.join("only-copy"), b"keep").unwrap();
    let linked = root.join("operation-bbbbbbbbbbbbbbbb");
    symlink(&outside, &linked).unwrap();
    expire(&unknown);
    expire(&failed);
    write();
    assert!(!failed.exists());
    assert_eq!(fs::read(unknown.join("only-copy")).unwrap(), b"keep");
    assert_eq!(fs::read(linked.join("only-copy")).unwrap(), b"keep");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn snapshot_delivery_stops_before_unprotected_handoff() {
    let steps = ["publish", "dependencies", "handoff"];
    for stop in 0..=steps.len() {
        let trace = std::cell::RefCell::new(Vec::new());
        let observe = |step, v: u8| {
            assert_eq!(v, 81);
            trace.borrow_mut().push(step);
            if steps.get(stop) == Some(&step) {
                Err(String::from(step))
            } else {
                Ok(())
            }
        };
        let outcome = chrono_inputs::test_support::delivery(
            81,
            |v| observe("publish", *v),
            |v| observe("dependencies", *v),
            |v| observe("handoff", v).map(|()| v),
        );
        assert_eq!(trace.into_inner(), steps[..steps.len().min(stop + 1)]);
        assert_eq!(
            outcome,
            steps.get(stop).map_or(Ok(81), |s| Err((*s).into()))
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn exported_snapshots_separate_payload_from_consumer_custody() {
    use chrono_inputs::test_support::{
        InputKind, export_snapshot, originals, primary_path, produce_snapshot,
    };
    let host = tempfile::tempdir().unwrap();
    let primary = ".chrono-harness/state/receipt.json";
    assert_eq!(
        primary_path(InputKind::Compose, "out", || Ok(primary)),
        Ok(primary)
    );
    assert_eq!(
        primary_path(InputKind::Compose, "out", || Err("no receipt".into())),
        Err("no receipt".into())
    );
    for kind in [InputKind::Pair, InputKind::Capture, InputKind::CaptureDelta] {
        assert_eq!(
            primary_path(kind, "out", || panic!("unexpected receipt")),
            Ok("out")
        );
    }
    let snapshot = json!({"files": {
        "a":{"blob":"z"}, "b":{"blob":"a"}, "c":{"blob":"z"},
        "d":{"absent":true}, "e":{"blob":null}, "f":{"blob":5}
    }});
    assert_eq!(originals(&[&snapshot]), ["a", "z"]);
    assert!(originals(&[&json!({})]).is_empty());
    let candidate = json!({"files":{"b":{"blob":"b"},"duplicate":{"blob":"a"}}});
    assert_eq!(originals(&[&snapshot, &candidate]), ["a", "b", "z"]);
    let local = produce_snapshot(host.path(), primary, snapshot.clone(), |_, _| {
        panic!("local export requested custody")
    })
    .unwrap();
    assert_eq!(export_snapshot(&local, None).unwrap(), snapshot);
    assert_eq!(serde_json::to_value(&local).unwrap(), snapshot);
    assert_eq!(format!("{local:?}"), format!("{snapshot:?}"));
    assert_eq!(local, snapshot);
    assert_eq!(snapshot, local);
    assert_eq!(local["files"]["a"]["blob"], "z");
    let guarded = produce_snapshot(host.path(), primary, snapshot.clone(), |_, request| {
        assert_eq!(request["path"], ".chrono-harness/state/receipt.json");
        assert_eq!(request["operation"], "protect-consumer");
        assert_eq!(request["producer"], "full-original");
        match request["consumer"].as_str() {
            Some("reader") => Ok(json!({"ticket":"held"})),
            Some("denied") => Err("no custody".into()),
            _ => panic!("unexpected request {request}"),
        }
    })
    .unwrap();
    assert_eq!(local, guarded);
    assert_eq!(
        export_snapshot(&guarded, Some("denied")),
        Err("no custody".into())
    );
    assert_eq!(
        export_snapshot(&guarded, Some("reader")).unwrap(),
        json!({"schema":"chrono-input-export/v1", "result":snapshot,
            "report_consumer":{"ticket":"held"}})
    );
    assert_eq!(serde_json::to_value(&guarded).unwrap(), snapshot);
    assert_ne!(guarded, json!({}));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retention_requests_are_lazy_and_keep_originals_and_errors() {
    use selection::retention_round_trip;
    use std::fs;
    let host = tempfile::tempdir().unwrap();
    let root = host.path();
    assert_eq!(
        retention_round_trip(root, |_, _| panic!("local store sent a request"), &[255]),
        Ok((false, false))
    );
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), "{}").unwrap();
    let reply = |_: &std::path::Path, request: Value| match request["operation"].as_str().unwrap() {
        "accepts" => {
            assert_eq!(
                request,
                json!({"operation":"accepts","producer":"full-original","path":"snapshot"})
            );
            Ok(json!(true))
        }
        "retain-read" => {
            assert_eq!(
                request,
                json!({"operation":"retain-read","path":"original"})
            );
            Ok(Value::Null)
        }
        "dependencies" => {
            assert_eq!(
                request,
                json!({"operation":"dependencies","path":"snapshot","originals":["original"]})
            );
            Ok(Value::Null)
        }
        "publish-text" => {
            assert_eq!(
                request,
                json!({"operation":"publish-text","producer":"full-original","path":"snapshot","text":"bytes","outcome":null})
            );
            Ok(json!(false))
        }
        _ => panic!("unexpected request {request}"),
    };
    assert_eq!(
        retention_round_trip(root, reply, b"bytes"),
        Ok((true, false))
    );
    assert!(
        retention_round_trip(root, reply, &[255])
            .unwrap_err()
            .contains("utf-8")
    );
    assert_eq!(
        retention_round_trip(root, |_, _| Err("producer failed".into()), b"bytes"),
        Err("producer failed".into())
    );
    let fail_read = |_: &std::path::Path, request: Value| match request["operation"].as_str() {
        Some("accepts") => Ok(json!(true)),
        Some("retain-read") => Err("read protection".into()),
        _ => panic!("continued after failed read protection"),
    };
    let fail_dependencies =
        |_: &std::path::Path, request: Value| match request["operation"].as_str() {
            Some("accepts") => Ok(json!(true)),
            Some("retain-read") => Ok(Value::Null),
            Some("dependencies") => Err("missing original".into()),
            _ => panic!("continued after failed dependency registration"),
        };
    assert_eq!(
        retention_round_trip(root, fail_read, b"bytes"),
        Err("read protection".into())
    );
    assert_eq!(
        retention_round_trip(root, fail_dependencies, b"bytes"),
        Err("missing original".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn failed_transfer_still_seals_and_preserves_the_copy_diagnostic() {
    use std::fs;
    let host = tempfile::tempdir().unwrap();
    let root = host.path().canonicalize().unwrap();
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), "{}").unwrap();
    let failure = selection::transfer_stages(&root, |root, req| {
        match req["operation"].as_str().unwrap() {
            "new-stage" => {
                let bytes = root
                    .join(req["directory"].as_str().unwrap())
                    .join("transfer.bytes");
                fs::File::create_new(&bytes).unwrap();
                Ok(json!({"path":bytes,"managed":false}))
            }
            "copy-original" => {
                fs::write(root.join("attempted"), req["target"].as_str().unwrap()).unwrap();
                Err("copy failed".into())
            }
            "seal-stage" => {
                let attempted = fs::read_to_string(root.join("attempted")).unwrap();
                assert_eq!(req["path"], attempted);
                fs::write(root.join("sealed"), []).unwrap();
                Err("seal failed".into())
            }
            _ => panic!("unexpected request {req}"),
        }
    })
    .unwrap_err();
    assert!(failure.starts_with("copy failed; input staging original: "));
    assert!(root.join("sealed").is_file());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn composition_transfers_share_one_private_directory_and_publish_only_final_blobs() {
    use std::fs;
    let host = tempfile::tempdir().unwrap();
    let root = host.path().canonicalize().unwrap();
    fs::create_dir_all(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), "{}").unwrap();
    selection::transfer_stages(&root, |root, req| {
        let staging = root.join(".chrono-harness/state/inputs/staging");
        assert_eq!(staging.read_dir().unwrap().count(), 1);
        let dir = staging.read_dir().unwrap().next().unwrap().unwrap().path();
        match req["operation"].as_str().unwrap() {
            "new-stage" => {
                assert_eq!(req["producer"], "inputs-scratch");
                assert_eq!(root.join(req["directory"].as_str().unwrap()), dir);
                assert_eq!(dir.read_dir().unwrap().count(), 1);
                let path = dir.join("transfer.bytes");
                fs::File::create_new(&path).unwrap();
                Ok(json!({"path":path,"managed":false}))
            }
            "copy-original" => {
                let target = std::path::Path::new(req["target"].as_str().unwrap());
                assert_eq!(target.parent().unwrap(), dir);
                let bytes = if req["path"] == "a" { b"abc" } else { b"def" };
                fs::write(target, bytes).unwrap();
                Ok(json!({"length":3,"sha256":selection::sha256(bytes)}))
            }
            "seal-stage" => Ok(Value::Null),
            "publish-file" => {
                assert_eq!(req["producer"], "full-original");
                assert_eq!(req["outcome"]["kind"], "input-blob");
                Ok(json!(false))
            }
            _ => panic!("unexpected request {req}"),
        }
    })
    .unwrap();
    assert_eq!(
        root.join(".chrono-harness/state/inputs/staging")
            .read_dir()
            .unwrap()
            .count(),
        0
    );
    for bytes in [b"abc", b"def"] {
        let path = root
            .join(".chrono-harness/state/inputs/blobs")
            .join(selection::sha256(bytes));
        assert_eq!(fs::read(path).unwrap(), bytes);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn clone_fallback_requires_a_filesystem_capability_error() {
    assert_eq!(
        selection::clone_unavailable(&std::io::Error::from_raw_os_error(libc::EINVAL)),
        cfg!(target_os = "linux")
    );
    for code in [libc::EXDEV, libc::EOPNOTSUPP, libc::ENOTTY, libc::ENOSYS] {
        assert!(selection::clone_unavailable(
            &std::io::Error::from_raw_os_error(code)
        ));
    }
    for code in [
        libc::ENOSPC,
        libc::EIO,
        libc::EPERM,
        libc::EACCES,
        libc::EEXIST,
    ] {
        assert!(!selection::clone_unavailable(
            &std::io::Error::from_raw_os_error(code)
        ));
    }
}

#[cfg(not(verus_keep_ghost))]
#[cfg(target_os = "macos")]
fn apfs_clone_id(path: &std::path::Path) -> Option<u64> {
    use std::os::fd::AsRawFd;
    let file = std::fs::File::open(path).unwrap();
    // Darwin sys/attr.h, ATTR_CMNEXT_CLONEID with FSOPT_ATTR_CMN_EXTENDED.
    let mut attrs = libc::attrlist {
        bitmapcount: 5,
        reserved: 0,
        commonattr: 0,
        volattr: 0,
        dirattr: 0,
        fileattr: 0,
        forkattr: 0x100,
    };
    let mut reply = [0u8; 12];
    // SAFETY: file lives through the call, and reply holds the length and one u64.
    let result = unsafe {
        libc::fgetattrlist(
            file.as_raw_fd(),
            std::ptr::from_mut(&mut attrs).cast(),
            reply.as_mut_ptr().cast(),
            reply.len(),
            0x20,
        )
    };
    if result != 0 {
        let error = std::io::Error::last_os_error();
        assert_eq!(error.kind(), std::io::ErrorKind::Unsupported, "{error}");
        return None;
    }
    assert_eq!(u32::from_ne_bytes(reply[..4].try_into().unwrap()), 12);
    Some(u64::from_ne_bytes(reply[4..].try_into().unwrap()))
}

#[cfg(not(verus_keep_ghost))]
fn report_only(_: &std::path::Path, request: Value) -> Result<Value, String> {
    assert_eq!(request["producer"], "full-original");
    assert_eq!(request["operation"], "publish-file");
    Ok(json!(false))
}

#[cfg(not(verus_keep_ghost))]
#[cfg(target_os = "macos")]
#[test]
fn cloned_snapshot_strips_source_attributes_without_editing_the_source() {
    use std::{fs, os::fd::AsRawFd};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), "{}").unwrap();
    let tool = root.join("input");
    fs::write(&tool, b"payload").unwrap();
    let source = fs::File::open(&tool).unwrap();
    let key = c"org.chrono-harness.fixture".as_ptr();
    // SAFETY: the file and one-byte value remain live during the call.
    let rc = unsafe { libc::fsetxattr(source.as_raw_fd(), key, b"x".as_ptr().cast(), 1, 0, 0) };
    assert_eq!(rc, 0, "{}", std::io::Error::last_os_error());
    let record = selection::store_with_policy(root, &tool, |host, request| {
        if request["operation"] == "retain-read" {
            assert_eq!(request, json!({"operation":"retain-read","path":"input"}));
            return Ok(Value::Null);
        }
        report_only(host, request)
    })
    .unwrap();
    let path = root.join(record["blob"].as_str().unwrap());
    let clone = fs::File::open(&path).unwrap();
    assert_eq!(fs::read(&path).unwrap(), b"payload");
    let size = |file: &fs::File| {
        // SAFETY: a zero-size query does not write to the null buffer.
        unsafe { libc::fgetxattr(file.as_raw_fd(), key, std::ptr::null_mut(), 0, 0, 0) }
    };
    assert_eq!(size(&source), 1);
    let result = size(&clone);
    let error = std::io::Error::last_os_error();
    assert_eq!(result, -1);
    assert_eq!(error.raw_os_error(), Some(libc::ENOATTR));
    if let Some(id) = apfs_clone_id(&tool) {
        assert_ne!(id, 0);
        assert_eq!(apfs_clone_id(&path), Some(id));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn declined_blob_keeps_local_clone_and_reserves_streamed_fallback() {
    use std::os::unix::fs::MetadataExt;
    let host = tempfile::tempdir().unwrap();
    let root = host.path().join("host");
    std::fs::create_dir_all(root.join(".chrono-harness")).unwrap();
    std::fs::write(root.join(".chrono-harness/retention.json"), "{}").unwrap();
    let tool = host.path().join("tool");
    std::fs::write(&tool, b"original").unwrap();
    let blobs = root.join(".chrono-harness/state/inputs/blobs");
    let blob = blobs.join(selection::sha256(b"original"));
    let capture = |reply| selection::store_with_policy(&root, &tool, reply);
    let err = capture(|_, _| Err("owner unavailable".into())).unwrap_err();
    assert!(err.contains("owner unavailable"));
    assert!(!blob.exists());
    capture(|_, request| {
        assert_eq!(request["operation"], "publish-file");
        assert_eq!(request["length"], 8);
        Ok(json!(true))
    })
    .unwrap();
    assert!(!blob.exists());

    let changed = capture(|_, request| {
        std::fs::write(request["source"].as_str().unwrap(), b"modified").unwrap();
        Ok(json!(false))
    })
    .unwrap_err();
    assert!(changed.contains("digest or length differs"), "{changed}");
    assert!(!blob.exists());
    std::fs::write(&tool, b"original").unwrap();
    selection::NO_CLONE.set(true);
    selection::RESERVE_ERROR.set(Some(std::io::Error::from_raw_os_error(libc::ENOSPC)));
    let err = capture(report_only).unwrap_err();
    assert!(err.contains("reserve 8 bytes"), "{err}");
    assert!(!blob.exists());
    capture(report_only).unwrap();
    let inode = std::fs::metadata(&blob).unwrap().ino();
    assert_ne!(inode, std::fs::metadata(&tool).unwrap().ino());
    #[cfg(target_os = "macos")]
    if let Some(id) = apfs_clone_id(&tool) {
        assert_ne!(id, 0);
        assert_eq!(apfs_clone_id(&blob), Some(id));
    }
    capture(report_only).unwrap();
    assert_eq!(std::fs::metadata(&blob).unwrap().ino(), inode);
    std::fs::write(&tool, b"replaced").unwrap();
    assert_eq!(std::fs::read(&blob).unwrap(), b"original");
    selection::NO_CLONE.set(true);
    let record = capture(report_only).unwrap();
    assert_eq!(record["sha256"], selection::sha256(b"replaced"));
    assert_eq!(blobs.read_dir().unwrap().count(), 2);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn candidate_reader_rejects_wrong_base_checkout_and_originals() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let base = "a".repeat(40);
    let check = |top: Value, head: Value| {
        let mut calls = 0;
        selection::verify_base_checkout(root, &base, |q| {
            calls += 1;
            match calls {
                1 => {
                    assert_eq!(q, json!({"mode":"scoped","config":null,"candidate":base}));
                    Ok(json!({"bound":false}))
                }
                2 => {
                    assert_eq!(q, json!({"op":"checkout-root"}));
                    Ok(top.clone())
                }
                3 => {
                    assert_eq!(q, json!({"op":"head"}));
                    Ok(head.clone())
                }
                _ => panic!("unexpected query"),
            }
        })
    };
    check(json!(root), json!(format!("{base}\n"))).unwrap();
    for stop in 1..=3 {
        let mut calls = 0;
        let result = selection::verify_base_checkout(root, &base, |_| {
            calls += 1;
            if calls == stop {
                return Err(format!("observation {stop}"));
            }
            Ok(json!(root))
        });
        assert_eq!(calls, stop);
        assert_eq!(result.unwrap_err(), format!("observation {stop}"));
    }
    let mut requests = Vec::new();
    let wrong_root = selection::verify_base_checkout(root, &base, |q| {
        requests.push(q);
        Ok(Value::Null)
    });
    assert_eq!(
        wrong_root.unwrap_err(),
        "E_INPUT_SCOPE: base checkout root differs"
    );
    assert_eq!(requests.len(), 2);
    assert_eq!(requests[1], json!({"op":"checkout-root"}));
    assert!(check(json!(root.parent()), json!(base)).is_err());
    assert!(check(json!(root), json!("b".repeat(40))).is_err());
    let snapshot = json!({"effective_path":"target","originals":{"entry":"selector","target":"original","table":"judges"}});
    let verify = |v: &Value| selection::verify_base_files(root, "entry", v);
    for (name, bytes) in [
        ("entry", "selector"),
        ("target", "original"),
        ("table", "judges"),
    ] {
        std::fs::write(root.join(name), bytes).unwrap();
    }
    verify(&snapshot).unwrap();
    let mut no_entry = snapshot.clone();
    no_entry["originals"]
        .as_object_mut()
        .unwrap()
        .remove("entry");
    assert_eq!(
        verify(&no_entry).unwrap_err(),
        "E_INPUT_SCOPE: missing base configuration"
    );
    for value in [json!("judgeS"), Value::Null, json!("judges\n")] {
        let mut changed = snapshot.clone();
        changed["originals"]["table"] = value;
        assert_eq!(
            verify(&changed).unwrap_err(),
            "E_INPUT_SCOPE: base file differs: table"
        );
    }
    let mut missing = snapshot.clone();
    missing["originals"]
        .as_object_mut()
        .unwrap()
        .remove("target");
    assert!(verify(&missing).is_err());
    std::fs::write(root.join("table"), "edited").unwrap();
    assert_eq!(
        verify(&snapshot).unwrap_err(),
        "E_INPUT_SCOPE: base file differs: table"
    );
    std::fs::remove_file(root.join("table")).unwrap();
    assert!(verify(&snapshot).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn current_capture_retains_each_build_without_a_declared_digest() {
    let roots = tempfile::tempdir().unwrap();
    let path = roots.path().canonicalize().unwrap().join("tool");
    let entry = "current.json";
    let fixed = json!({"schema_version":5,"protocol":{"timeout_seconds":8,"stdout_limit_bytes":4096},
        "tools":[{"id":"tool","program":".chrono-harness/bin/tool"}],
        "environment":{"inherit":[],"inputs":[{"id":"member","location":".chrono-harness/bin/tool","presence":"present"}]}});
    let capture = |config: Value| {
        let endpoint = selection::Endpoint {
            values: BTreeMap::from([(entry.to_owned(), config.clone())]),
            effective_path: entry.into(),
            selection: None,
        };
        let ids = BTreeSet::from(["member".to_owned()]);
        let root = tempfile::tempdir_in(roots.path()).unwrap();
        let mut calls = 0;
        let result=selection::capture_with_plan(root.path(),entry,&"d".repeat(40),".chrono-harness/state/current.json",&endpoint,selection::CaptureScope::Required(&ids),|cmd,bytes|{
            assert_eq!(cmd.program,"chrono-judge-registration");
            let request:Value=serde_json::from_slice(bytes).unwrap();
            calls+=1;
            let reply=if calls==1 {
                assert_eq!(cmd.args,["input-profile-v1"]);
                assert_eq!(request,json!({"config":config,"inspect_execution_units":false}));
                json!({"credential_environment":[],"has_execution_units":null})
            } else {
                assert_eq!(cmd.args,["capture-plan-v1"]);
                assert_eq!(request,json!({"config":entry,"documents":endpoint.values,"unit":null,"required":["member"]}));
                json!({"schema":"chrono-input-snapshot/v2","selection":null,"effective_config":entry,"required":["member"],"installed_paths":{"member":path}})
            };
            Ok((0,serde_json::to_vec(&reply).unwrap(),vec![]))
        }).map(|s|s["files"]["member"]["sha256"].clone());
        assert_eq!(calls, 2);
        result
    };
    assert_eq!(
        capture(fixed.clone()).unwrap_err(),
        "E_INPUT_READ: unexpected absence: member"
    );
    for body in [b"build A", b"build B"] {
        std::fs::write(&path, body).unwrap();
        assert_eq!(capture(fixed.clone()).unwrap(), selection::sha256(body));
    }
    for field in ["sha256", "length"] {
        let mut injected = fixed.clone();
        injected["environment"]["inputs"][0][field] = Value::Null;
        assert!(
            capture(injected)
                .unwrap_err()
                .contains("unexpected input identity")
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn projected_capture_keeps_exact_originals_and_rejects_widening_or_missing_bytes() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let roots = tempfile::tempdir().unwrap();
    let installation = roots.path().canonicalize().unwrap().join("tool");
    std::fs::write(&installation, b"installed bytes").unwrap();
    let digest = selection::sha256(b"installed bytes");
    let entry = "config.json";
    let output = ".chrono-harness/state/delta.json";
    let capture = |endpoint_root: &std::path::Path, commit: &str, id: &str, reply: Value| {
        let config = json!({
            "schema_version":3,
            "protocol":{"timeout_seconds":8,"stdout_limit_bytes":4096},
            "tools":[
                {"id":"tool","program":".chrono-harness/bin/tool"},
                {"id":"unused","program":".chrono-harness/bin/unused"}
            ],
            "environment":{"inherit":["PATH"],"inputs":[
                {"id":id,"location":".chrono-harness/bin/tool","presence":"present","sha256":digest},
                {"id":"unused","location":".chrono-harness/bin/unused","presence":"present","sha256":"a".repeat(64)}
            ]}
        });
        let endpoint = selection::Endpoint {
            values: BTreeMap::from([(entry.to_owned(), config)]),
            effective_path: entry.into(),
            selection: None,
        };
        let ids = BTreeSet::from([id.to_owned()]);
        selection::capture_with_plan(
            endpoint_root,
            entry,
            commit,
            output,
            &endpoint,
            selection::CaptureScope::Required(&ids),
            |cmd, input| {
                assert_eq!(cmd.args, ["capture-plan-v1"]);
                assert_eq!(
                    serde_json::from_slice::<Value>(input).unwrap(),
                    json!({"config":entry,"documents":endpoint.values,"unit":null,"required":[id]})
                );
                Ok((0, serde_json::to_vec(&reply).unwrap(), vec![]))
            },
        )
    };
    let reply = |id: &str| {
        json!({
            "schema":"chrono-input-snapshot/v2","effective_config":entry,"selection":null,
            "required":[id],"installed_paths":{(id):installation}
        })
    };
    let base = roots.path().join("base");
    let candidate = roots.path().join("candidate");
    std::fs::create_dir(&base).unwrap();
    std::fs::create_dir(&candidate).unwrap();
    let base_oid = "a".repeat(40);
    let candidate_oid = "b".repeat(40);
    let mut wide = reply("base-tool");
    wide["required"] = json!(["base-tool", "unused"]);
    assert!(
        capture(&base, &base_oid, "base-tool", wide)
            .unwrap_err()
            .contains("projected input IDs")
    );
    let mut unexpected_mapping = reply("base-tool");
    unexpected_mapping["installed_paths"]["unused"] = json!(installation);
    assert!(
        capture(&base, &base_oid, "base-tool", unexpected_mapping)
            .unwrap_err()
            .contains("invalid installed tool mapping for unused")
    );
    let mut missing = reply("base-tool");
    missing["installed_paths"]["base-tool"] = json!(roots.path().join("absent"));
    assert!(
        capture(&base, &base_oid, "base-tool", missing)
            .unwrap_err()
            .contains("digest or presence")
    );
    std::fs::write(&installation, b"replacement").unwrap();
    assert!(
        capture(&base, &base_oid, "base-tool", reply("base-tool"))
            .unwrap_err()
            .contains("digest or presence")
    );
    assert!(!base.join(output).exists());
    std::fs::write(&installation, b"installed bytes").unwrap();
    std::fs::set_permissions(&installation, std::fs::Permissions::from_mode(0o755)).unwrap();
    let a = capture(&base, &base_oid, "base-tool", reply("base-tool")).unwrap();
    let b = capture(
        &candidate,
        &candidate_oid,
        "candidate-tool",
        reply("candidate-tool"),
    )
    .unwrap();
    let base_blob = base.join(a["files"]["base-tool"]["blob"].as_str().unwrap());
    let candidate_blob = candidate.join(b["files"]["candidate-tool"]["blob"].as_str().unwrap());
    let source = std::fs::metadata(&installation).unwrap();
    for path in [&base_blob, &candidate_blob] {
        let metadata = std::fs::metadata(path).unwrap();
        assert_ne!(metadata.ino(), source.ino());
        assert_eq!(metadata.mode() & 0o777, 0o600);
        #[cfg(target_os = "macos")]
        if let Some(id) = apfs_clone_id(&installation) {
            assert_ne!(id, 0);
            assert_eq!(apfs_clone_id(path), Some(id));
        }
    }
    std::fs::write(&installation, b"upgraded").unwrap();
    std::fs::remove_file(&installation).unwrap();
    let pair = policy::pair(
        &candidate,
        &base,
        output,
        &candidate,
        output,
        ".chrono-harness/state/pair.json",
    )
    .unwrap();
    for (key, commit, id, original) in [
        ("base", base_oid, "base-tool", &a),
        ("candidate", candidate_oid, "candidate-tool", &b),
    ] {
        assert_eq!(&pair[key], &**original);
        assert_eq!(pair[key]["commit"], commit);
        assert_eq!(
            pair[key]["environment"]["PATH"],
            std::env::var("PATH").unwrap()
        );
        assert_eq!(pair[key]["files"].as_object().unwrap().len(), 1);
        assert_eq!(pair[key]["files"][id]["sha256"], digest);
    }
    std::fs::write(&base_blob, b"local change").unwrap();
    std::fs::remove_file(&base_blob).unwrap();
    assert_eq!(std::fs::read(candidate_blob).unwrap(), b"installed bytes");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn bulk_selection_verifies_each_response_after_the_runner_streams() {
    use selection::{CommandSpec, run_with};
    use std::{
        cell::RefCell,
        io::Write,
        os::unix::process::ExitStatusExt,
        process::{ExitStatus, Output},
    };
    let request = br#"{"base":{},"candidate":{}}"#;
    let response = serde_json::to_vec(&json!(["x".repeat(256)])).unwrap();
    for (program, op) in [
        ("chrono-judge-routes", "global-selection"),
        ("chrono-judge-registration", "collection-inputs-v1"),
        ("chrono-judge-filemap", "endpoint-tests"),
    ] {
        let spec = CommandSpec {
            program: program.into(),
            args: vec![op.into()],
            env: BTreeMap::from([("PATH".into(), "/tools".into())]),
            timeout_seconds: 10,
            output_limit_bytes: 80,
        };
        let sent = RefCell::new(Vec::new());
        struct Pipe<'a>(&'a RefCell<Vec<u8>>);
        impl Write for Pipe<'_> {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                self.0.borrow_mut().write(bytes)
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let (_, bytes, _) = run_with(std::path::Path::new("/mock"), &spec, request, |command| {
            assert_eq!(command.get_args().collect::<Vec<_>>(), ["run-command-v1"]);
            Ok((Pipe(&sent), || {
                let wire = sent.borrow();
                let at = wire.iter().position(|b| *b == b'\n').unwrap();
                let header: Value = serde_json::from_slice(&wire[..at]).unwrap();
                assert_eq!(header["env"]["PATH"], "/tools");
                let peer = chrono_bulk::Receiver::parse(
                    op,
                    header["env"][chrono_bulk::ENV].as_str().unwrap(),
                    4096,
                    4096,
                )
                .unwrap();
                assert_eq!(peer.read(&wire[at + 1..]).unwrap(), request);
                let mut stdout =
                    br#"{"exit_code":0,"stdout_length":80,"stderr_length":0}"#.to_vec();
                stdout.push(b'\n');
                peer.write(&mut stdout, &response).unwrap();
                Ok(Output {
                    status: ExitStatus::from_raw(0),
                    stdout,
                    stderr: vec![],
                })
            }))
        })
        .unwrap();
        assert_eq!(bytes, response);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn command_frames_close_before_wait_even_on_short_or_failed_writes() {
    use chrono_inputs::test_support::{CommandSpec, run_with};
    use std::{
        cell::{Cell, RefCell},
        io::{self, Write},
        os::unix::process::ExitStatusExt,
        path::Path,
        process::{ExitStatus, Output},
    };
    struct Pipe<'a> {
        sent: &'a RefCell<Vec<u8>>,
        closed: &'a Cell<bool>,
        fail_at: usize,
    }
    impl Write for Pipe<'_> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let mut sent = self.sent.borrow_mut();
            if sent.len() == self.fail_at {
                return Err(io::Error::other("pipe"));
            }
            let n = bytes.len().min(3).min(self.fail_at - sent.len());
            sent.extend_from_slice(&bytes[..n]);
            Ok(n)
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    impl Drop for Pipe<'_> {
        fn drop(&mut self) {
            self.closed.set(true);
        }
    }
    let root = Path::new("/mock/root with space");
    let spec = CommandSpec {
        program: "reader".into(),
        args: vec!["a\nb".into()],
        env: [("KEY".into(), "value".into())].into(),
        timeout_seconds: 17,
        output_limit_bytes: 2,
    };
    let header = b"{\"program\":\"reader\",\"args\":[\"a\\nb\"],\"env\":{\"KEY\":\"value\"},\"timeout_seconds\":17,\"output_limit_bytes\":2}\n";
    let body = b"\0\xff\n";
    let reply = b"{\"exit_code\":7,\"stdout_length\":2,\"stderr_length\":2}\n\xff\0\n!";
    let invoke = |fail_at: usize, status: i32, stdout: &[u8], stderr: &[u8]| {
        let sent = RefCell::new(Vec::new());
        let closed = Cell::new(false);
        let joined = Cell::new(false);
        let result = run_with(root, &spec, body, |command| {
            assert_eq!(command.get_program(), "chrono-harness");
            assert_eq!(command.get_current_dir(), Some(root));
            assert_eq!(command.get_args().collect::<Vec<_>>(), ["run-command-v1"]);
            Ok((
                Pipe {
                    sent: &sent,
                    closed: &closed,
                    fail_at,
                },
                || {
                    assert!(closed.get());
                    joined.set(true);
                    if status < 0 {
                        return Err(io::Error::other("wait"));
                    }
                    Ok(Output {
                        status: ExitStatus::from_raw(status << 8),
                        stdout: stdout.to_vec(),
                        stderr: stderr.to_vec(),
                    })
                },
            ))
        });
        assert!(joined.get());
        let wire = [header.as_slice(), body].concat();
        assert_eq!(sent.into_inner(), &wire[..fail_at.min(wire.len())]);
        result
    };
    assert_eq!(
        invoke(usize::MAX, 0, reply, b""),
        Ok((7, vec![255, 0], vec![10, 33]))
    );
    for stop in [0, header.len() - 1, header.len() + 1] {
        assert_eq!(invoke(stop, 0, reply, b"").unwrap_err(), "pipe");
        assert_eq!(invoke(stop, 2, b"", b"bad\n\n").unwrap_err(), "bad");
        assert_eq!(invoke(stop, -1, b"", b"").unwrap_err(), "wait");
    }
    assert_eq!(
        invoke(usize::MAX, 0, b"{}", b"").unwrap_err(),
        "invalid command result header"
    );
    for bad in [
        &reply[..reply.len() - 1],
        b"{\"exit_code\":0,\"stdout_length\":3,\"stderr_length\":0}\nabc",
        b"{\"exit_code\":0,\"stdout_length\":0,\"stderr_length\":3}\nabc",
    ] {
        assert_eq!(
            invoke(usize::MAX, 0, bad, b"").unwrap_err(),
            "invalid command result lengths"
        );
    }
    assert!(
        invoke(usize::MAX, 0, b"{}\n", b"")
            .unwrap_err()
            .contains("exit_code")
    );
    assert!(
        invoke(usize::MAX, 3, b"", b"")
            .unwrap_err()
            .contains("run-command-v1")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn git_session_closes_the_request_stream_before_waiting_and_keeps_error_precedence() {
    use chrono_inputs::test_support::git_conversation;
    use std::{
        cell::{Cell, RefCell},
        io::{self, Cursor, Write},
        os::unix::process::ExitStatusExt,
        process::ExitStatus,
    };
    struct Input<'a>(&'a RefCell<Vec<u8>>, &'a Cell<bool>, &'a Cell<usize>);
    impl Write for Input<'_> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            self.0.borrow_mut().extend_from_slice(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            self.2.set(self.2.get() + 1);
            Ok(())
        }
    }
    impl Drop for Input<'_> {
        fn drop(&mut self) {
            self.1.set(true);
        }
    }
    let run = |responses: &[u8], code: Option<i32>| {
        let bytes = RefCell::new(Vec::new());
        let closed = Cell::new(false);
        let flushed = Cell::new(0);
        let waited = Cell::new(false);
        let result = git_conversation(
            Input(&bytes, &closed, &flushed),
            Cursor::new(responses),
            || {
                assert!(closed.get());
                waited.set(true);
                code.map(|n| ExitStatus::from_raw(n << 8))
                    .ok_or_else(|| io::Error::other("wait failed"))
            },
            |exchange| {
                exchange(json!({"op":"head"}))?;
                exchange(json!({"op":"checkout-root"}))
            },
        );
        assert!(waited.get());
        let first = b"{\"op\":\"head\"}\n";
        let both = b"{\"op\":\"head\"}\n{\"op\":\"checkout-root\"}\n";
        if responses.starts_with(b"{\"Ok\"") {
            assert_eq!(*bytes.borrow(), both);
            assert_eq!(flushed.get(), 2);
        } else {
            assert_eq!(*bytes.borrow(), first);
            assert_eq!(flushed.get(), 1);
        }
        result
    };
    let ok = b"{\"Ok\":\"commit\"}\n{\"Ok\":\"checkout\"}\n";
    assert_eq!(run(ok, Some(0)), Ok(json!("checkout")));
    assert_eq!(
        run(ok, Some(7)),
        Err("chrono-harness git-facts-v1: exit status: 7".into())
    );
    assert_eq!(
        run(b"", Some(0)),
        Err("git-facts-v1 ended before its response".into())
    );
    assert!(
        run(b"?\n", Some(0))
            .unwrap_err()
            .starts_with("invalid git facts:")
    );
    assert_eq!(run(b"{\"Err\":\"first\"}\n", Some(7)), Err("first".into()));
    assert_eq!(
        run(b"{\"Err\":\"first\"}\n", None),
        Err("wait failed".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn artifact_process_reuses_pipes_and_inherits_only_the_staged_lease() {
    use std::{fs, process::Command};
    selection::ARTIFACT_COMMAND.set(Some(|request, lease| {
        assert_eq!(request.get_program(), "chrono-harness");
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_retention-fixture"));
        cmd.env_clear()
            .current_dir(request.get_current_dir().unwrap())
            .args(request.get_args());
        if let Some(fd) = lease {
            cmd.env("LEASE", fd.to_string());
        }
        cmd
    }));
    for mode in ["plain", "lease", "reject", "exit"] {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        fs::create_dir(root.join(".chrono-harness")).unwrap();
        fs::write(root.join(".chrono-harness/retention.json"), "{}").unwrap();
        fs::write(root.join("mode"), mode).unwrap();
        let result = selection::retention_session(root, mode == "lease");
        assert!(root.join("started").is_file());
        if mode == "exit" {
            assert_eq!(
                result.unwrap_err(),
                "artifact producer ended before its response: exit status: 7"
            );
            continue;
        }
        let mut expected =
            vec![json!({"operation":"accepts","producer":"full-original","path":"snapshot"})];
        if mode == "reject" {
            assert_eq!(result.unwrap_err(), "denied");
        } else {
            assert_eq!(result, Ok(true));
            expected.push(json!({"operation":"retain-read","path":"original"}));
        }
        let closed = fs::read_to_string(root.join("closed")).unwrap();
        let observed: Vec<Value> = closed
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(observed, expected);
    }
    selection::ARTIFACT_COMMAND.set(None);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn artifact_session_preserves_requests_replies_and_terminal_order() {
    use chrono_inputs::test_support::exchange;
    use std::{
        cell::{Cell, RefCell},
        io::{self, Cursor, Write},
        os::unix::process::ExitStatusExt,
        process::ExitStatus,
    };

    struct Request<'a> {
        bytes: &'a RefCell<Vec<u8>>,
        closed: &'a Cell<bool>,
        flushes: &'a Cell<usize>,
        failure: Option<&'static str>,
    }
    impl Write for Request<'_> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            if self.failure == Some("write") || (self.failure == Some("newline") && bytes == b"\n")
            {
                return Err(io::Error::other(self.failure.unwrap()));
            }
            self.bytes.borrow_mut().extend_from_slice(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            self.flushes.set(self.flushes.get() + 1);
            if self.failure == Some("flush") {
                Err(io::Error::other("flush"))
            } else {
                Ok(())
            }
        }
    }
    impl Drop for Request<'_> {
        fn drop(&mut self) {
            self.closed.set(true);
        }
    }

    let bytes = RefCell::new(Vec::new());
    let closed = Cell::new(false);
    let flushes = Cell::new(0);
    let open = |failure| {
        Some(Request {
            bytes: &bytes,
            closed: &closed,
            flushes: &flushes,
            failure,
        })
    };
    let message = json!({"operation":"accepts"});
    let unexpected_wait = || panic!("unexpected child wait");
    let mut input = open(None);
    let mut replies = Cursor::new(b"{\"Ok\":true}\n{\"Err\":\"producer error\"}\n!\n\n");
    assert_eq!(
        exchange(&mut input, &mut replies, &message, unexpected_wait),
        Ok(true)
    );
    assert_eq!(bytes.borrow().as_slice(), b"{\"operation\":\"accepts\"}\n");
    assert_eq!(flushes.get(), 1);
    assert_eq!(
        exchange::<bool>(&mut input, &mut replies, &message, unexpected_wait),
        Err("producer error".into())
    );
    for _ in 0..2 {
        assert!(
            exchange::<bool>(&mut input, &mut replies, &message, unexpected_wait)
                .unwrap_err()
                .starts_with("invalid artifact response:")
        );
    }
    let eof = exchange::<bool>(&mut input, &mut replies, &message, || {
        assert!(closed.get());
        Ok(ExitStatus::from_raw(7 << 8))
    });
    assert_eq!(
        eof,
        Err("artifact producer ended before its response: exit status: 7".into())
    );
    assert_eq!(
        exchange::<bool>(&mut input, &mut replies, &message, unexpected_wait),
        Err("artifact producer has ended".into())
    );

    assert_eq!(flushes.get(), 5);
    for (failure, prefix, attempts) in [
        ("write", "", 0),
        ("newline", "{\"operation\":\"accepts\"}", 0),
        ("flush", "{\"operation\":\"accepts\"}\n", 1),
    ] {
        bytes.borrow_mut().clear();
        flushes.set(0);
        let mut replies = Cursor::new(b"unread");
        assert_eq!(
            exchange::<bool>(
                &mut open(Some(failure)),
                &mut replies,
                &message,
                unexpected_wait
            ),
            Err(failure.into())
        );
        assert_eq!(replies.position(), 0);
        assert_eq!(bytes.borrow().as_slice(), prefix.as_bytes());
        assert_eq!(flushes.get(), attempts);
    }
    let bad_utf8 = exchange::<bool>(
        &mut open(None),
        &mut Cursor::new([0xff]),
        &message,
        unexpected_wait,
    );
    assert_eq!(
        bad_utf8.unwrap_err(),
        io::Error::new(
            io::ErrorKind::InvalidData,
            "stream did not contain valid UTF-8"
        )
        .to_string()
    );
    let wait_error = exchange::<bool>(&mut open(None), &mut Cursor::new([]), &message, || {
        Err(io::Error::other("wait failed"))
    });
    assert_eq!(wait_error, Err("wait failed".into()));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn capture_requires_a_fixed_sysroot_mapping_and_passes_the_retained_environment() {
    let entry = "config.json";
    let policy = json!({
        "schema_version":4,"protocol":{"timeout_seconds":8,"stdout_limit_bytes":4096},
        "tools":[{"id":"verus","program":".chrono-harness/bin/verus"}],
        "environment":{"inputs":[{"id":"std","location":"lib/rustlib/target/libstd.rlib",
            "presence":"present","sha256":"a".repeat(64),"length":42,
            "relative_to_sysroot":{"tool":"verus","toolchain":"1.95.0-target","target":"target"}}]}
    });
    let inherited = json!({"HOME":"/users/build","RUSTUP_HOME":null,"GH_TOKEN":null});
    let run = |fixed: Value, required: Value, paths: Value| {
        let endpoint = selection::Endpoint {
            values: BTreeMap::from([(entry.into(), fixed)]),
            effective_path: entry.into(),
            selection: None,
        };
        let reply = json!({"schema":"chrono-input-snapshot/v2","effective_config":entry,
            "selection":null,"required":required,"installed_paths":paths});
        selection::capture_plan(
            entry,
            &endpoint,
            selection::CaptureScope::All,
            "/tools",
            inherited.as_object().unwrap(),
            |command, request| {
                assert_eq!(
                    command.env,
                    BTreeMap::from([("PATH".into(), "/tools".into())])
                );
                let request: Value = serde_json::from_slice(request).unwrap();
                assert_eq!(request["inherited_environment"], inherited);
                Ok((0, serde_json::to_vec(&reply).unwrap(), vec![]))
            },
        )
    };
    let endpoint = selection::Endpoint {
        values: BTreeMap::from([(entry.into(), policy.clone())]),
        effective_path: entry.into(),
        selection: None,
    };
    let release = std::path::Path::new("/downloads/toolchains");
    let error = selection::capture_plan_from(
        entry,
        &endpoint,
        selection::CaptureScope::All,
        "/tools",
        inherited.as_object().unwrap(),
        Some(release),
        Some(("old", "new", "old")),
        |command, bytes| {
            assert_eq!(command.args, ["baseline-capture-plan-v1"]);
            let query: Value = serde_json::from_slice(bytes).unwrap();
            assert_eq!(query["capture"]["baseline"], true);
            assert_eq!(
                query["capture"]["endpoint"],
                json!({"base":"old","candidate":"new","commit":"old"})
            );
            assert_eq!(query["release_toolchains"], json!(release));
            assert_eq!(query["capture"]["inherited_environment"], inherited);
            assert_eq!(query["capture"]["documents"][entry], policy);
            Ok((
                2,
                vec![],
                b"sysroot member digest or length differs".to_vec(),
            ))
        },
    );
    assert_eq!(
        error.err().unwrap(),
        "sysroot member digest or length differs"
    );
    let root = tempfile::tempdir().unwrap();
    let base = "1".repeat(40);
    let candidate = "2".repeat(40);
    for (from, to, commit) in [(&base, &candidate, &candidate), (&base, &base, &base)] {
        let args = [
            "capture",
            "--host-root",
            ".",
            "--output",
            "report.json",
            "--config",
            "config.json",
            "--base",
            from,
            "--candidate",
            to,
            "--commit",
            commit,
            "--release-toolchains",
            "/archives",
        ]
        .map(str::to_owned);
        assert!(
            chrono_inputs::run(root.path(), &args)
                .unwrap_err()
                .contains("distinct base")
        );
    }
    let valid = json!({"std":"/toolchains/1.95.0-target/lib/rustlib/target/libstd.rlib"});
    assert!(run(policy.clone(), json!(["std"]), valid.clone()).is_ok());
    assert!(run(policy.clone(), json!([]), json!({})).is_ok());
    assert!(run(policy.clone(), json!([]), valid.clone()).is_err());
    assert!(run(policy.clone(), json!(["std"]), json!({})).is_err());
    for path in [
        "relative/lib/rustlib/target/libstd.rlib",
        "/toolchains/lib/rustlib/target/notlibstd.rlib",
        "/toolchains/notlib/rustlib/target/libstd.rlib",
        "/toolchains/../lib/rustlib/target/libstd.rlib",
    ] {
        assert!(run(policy.clone(), json!(["std"]), json!({"std":path})).is_err());
    }
    let mut native = policy.clone();
    native["tools"][0] = json!({"id":"rustc","program":".chrono-harness/bin/rustc"});
    native["environment"]["inputs"][0]["relative_to_sysroot"]["tool"] = json!("rustc");
    assert!(run(native.clone(), json!(["std"]), valid.clone()).is_ok());
    native["tools"][0]["program"] = json!(".chrono-harness/bin/cargo");
    assert!(run(native, json!(["std"]), valid.clone()).is_err());
    let mut wrong = policy;
    wrong["environment"]["inputs"][0]["relative_to_sysroot"]["tool"] = json!("unregistered");
    assert!(run(wrong, json!(["std"]), valid).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn linux_system_capture_binds_blob_and_rechecks_the_link_origin() {
    let root = tempfile::tempdir().unwrap();
    let effective = "linux.json";
    let entry = "config.json";
    let terminal = root.path().canonicalize().unwrap().join("python3.12");
    let location = terminal.with_file_name("python3");
    let alias = json!({"platform":"linux-x86_64","resolved":terminal,
        "links":[{"path":location,"target":"python3.12"}]});
    let bytes = b"known launcher bytes";
    std::fs::write(&terminal, bytes).unwrap();
    let digest = selection::sha256(bytes);
    let selected = json!({"schema":"chrono-registry-selection/v1","path":entry,"platform":"linux-x86_64","config_path":effective});
    let fixed = json!({"schema_version":4,"protocol":{"timeout_seconds":8,"stdout_limit_bytes":4096},
        "environment":{"inherit":[],"inputs":[{"id":"python","location":location,"presence":"present","sha256":digest,"length":bytes.len(),"system_alias":alias}]}});
    let endpoint = selection::Endpoint {
        values: BTreeMap::from([(effective.into(), fixed)]),
        effective_path: effective.into(),
        selection: Some(selected.clone()),
    };
    let reply = json!({"schema":"chrono-input-snapshot/v3","effective_config":effective,"selection":selected,"required":["python"],
        "system_aliases":{"python":{"alias":alias,"sha256":digest,"length":bytes.len()}}});
    let output = ".chrono-harness/state/endpoint.json";
    let collect =
        |endpoint: &selection::Endpoint, first: &Value, recheck_code: i32, second: &Value| {
            let mut calls = 0;
            let result = selection::capture_with_plan(
                root.path(),
                entry,
                &"a".repeat(40),
                output,
                endpoint,
                selection::CaptureScope::All,
                |cmd, wire| {
                    assert_eq!(cmd.program, "chrono-judge-registration");
                    if cmd.args == ["input-profile-v1"] {
                        let req: Value = serde_json::from_slice(wire).unwrap();
                        assert_eq!(req["inspect_execution_units"], false);
                        assert_eq!(req["config"], endpoint.values[effective]);
                        return Ok((
                            0,
                            br#"{"credential_environment":[],"has_execution_units":null}"#.to_vec(),
                            vec![],
                        ));
                    }
                    assert_eq!(cmd.args, ["capture-plan-v1"]);
                    let request: Value = serde_json::from_slice(wire).unwrap();
                    calls += 1;
                    if calls == 1 {
                        assert!(request.get("required").is_none());
                        Ok((0, serde_json::to_vec(first).unwrap(), vec![]))
                    } else {
                        assert_eq!(calls, 2);
                        assert_eq!(request["required"], json!(["python"]));
                        Ok((
                            recheck_code,
                            serde_json::to_vec(second).unwrap(),
                            b"link changed".to_vec(),
                        ))
                    }
                },
            );
            (result, calls)
        };
    let capture = |first: &Value, code| collect(&endpoint, first, code, &reply);
    let mut missing = reply.clone();
    missing.as_object_mut().unwrap().remove("system_aliases");
    assert!(
        capture(&missing, 0)
            .0
            .unwrap_err()
            .contains("missing Linux alias observation")
    );
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        assert!(
            capture(&reply, 0)
                .0
                .unwrap_err()
                .contains("invalid system alias")
        );
        return;
    }
    let mut wrong = reply.clone();
    wrong["system_aliases"]["python"]["length"] = json!(bytes.len() + 1);
    assert!(
        capture(&wrong, 0)
            .0
            .unwrap_err()
            .contains("fixed declaration")
    );
    let mut wrong = reply.clone();
    wrong["system_aliases"]["python"]["alias"]["links"][0]["target"] = json!("other");
    assert!(
        capture(&wrong, 0)
            .0
            .unwrap_err()
            .contains("fixed declaration")
    );
    let (failed, calls) = capture(&reply, 2);
    assert!(failed.unwrap_err().contains("link changed"));
    assert_eq!(calls, 2);
    assert!(!root.path().join(output).exists());
    let mut current = endpoint;
    let config = current.values.get_mut(effective).unwrap();
    config["schema_version"] = json!(5);
    let row = config["environment"]["inputs"][0].as_object_mut().unwrap();
    row.remove("sha256");
    row.remove("length");
    let mut changed = reply.clone();
    changed["system_aliases"]["python"]["sha256"] = json!(selection::sha256(b"new launcher"));
    let (failed, calls) = collect(&current, &reply, 0, &changed);
    assert_eq!(calls, 2);
    assert_eq!(
        failed.unwrap_err(),
        "E_INPUT_READ: system alias observation changed during capture"
    );
    assert!(!root.path().join(output).exists());
    let (valid, calls) = collect(&current, &reply, 0, &reply);
    valid.unwrap();
    assert_eq!(calls, 2);
    let snapshot: Value =
        serde_json::from_slice(&std::fs::read(root.path().join(output)).unwrap()).unwrap();
    assert_eq!(snapshot["files"]["python"]["system_alias"], alias);
    assert_eq!(
        std::fs::read(
            root.path()
                .join(snapshot["files"]["python"]["blob"].as_str().unwrap())
        )
        .unwrap(),
        bytes
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn git_session_preserves_wait_then_read_then_exit_errors() {
    use selection::session_result;
    let read = || Err::<usize, _>("read".to_owned());
    let exit = || Ok(Some("exit".to_owned()));
    assert_eq!(
        session_result(read(), Err("wait".into())).unwrap_err(),
        "wait"
    );
    assert_eq!(session_result(read(), exit()).unwrap_err(), "read");
    assert_eq!(session_result(Ok(42), exit()).unwrap_err(), "exit");
    assert_eq!(session_result(Ok(42), Ok(None)), Ok(42));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn registry_and_checkout_use_distinct_requests_and_only_check_base_originals() {
    use chrono_inputs::composition::CompositionEndpoint::{Base, Candidate};
    use selection::EndpointView::{CheckedOut, Registry};
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    std::fs::write(root.join("config"), b"fixed").unwrap();
    let config = json!({"mode":"config","config":"config","base":"old","candidate":"new"});
    let base = json!({"op":"registry-snapshot","endpoint":"base"});
    let expected = [
        config.clone(),
        base.clone(),
        json!({"op":"tree-entries","endpoint":"base","retain_output_modes":false}),
        json!({"op":"checked-out-snapshot","endpoint":"candidate"}),
        json!({"op":"tree-entries","endpoint":"candidate","retain_output_modes":true}),
    ];
    for original in ["fixed", "wrong"] {
        let mut requests = Vec::new();
        let views = selection::exchange_views(
            "config",
            "old",
            "new",
            [Registry(Base), CheckedOut(Candidate)],
            Some(root),
            &mut |request| {
                requests.push(request.clone());
                let mut value = json!({
                    "values":{"config":{"registries":{"filemap":"map","projects":"p"},"protocol":{}},
                        "map":{"reserved_files":[{}],"files":[]}},
                    "effective_path":"config","selection":null
                });
                match request["op"].as_str() {
                    None => return Ok(Value::Null),
                    Some("registry-snapshot") => value["originals"] = json!({"config":original}),
                    Some("checked-out-snapshot") => {}
                    Some("tree-entries") => return Ok(json!({"file":{"mode":"100644"}})),
                    _ => panic!("unexpected Git query"),
                }
                Ok(value)
            },
            |request, protocol| {
                assert_eq!(protocol, &json!({}));
                assert_eq!(request["projects_path"], "p");
                assert_eq!(request["tree"], json!({"file":"100644"}));
                Ok(
                    json!({"file_origins":{"file":{"path":"map","pointer":"/reserved_files/0"}},
                    "filemap":{"files":[{"path":"file"}]}}),
                )
            },
        );
        if original == "fixed" {
            assert_eq!(requests, expected);
            let views = views.unwrap();
            assert_eq!(views.len(), 2);
            for endpoint in views {
                assert_eq!(endpoint.values["map"], json!({"files":[{"path":"file"}]}));
            }
        } else {
            assert_eq!(requests, [config.clone(), base.clone()]);
            assert_eq!(
                views.err().unwrap(),
                "E_INPUT_SCOPE: base file differs: config"
            );
        }
    }
    let mut requests = Vec::new();
    let failure = selection::exchange_views(
        "config",
        "old",
        "new",
        [Registry(Base), Registry(Candidate)],
        None,
        &mut |request| {
            requests.push(request.clone());
            if request == base {
                Ok(json!({"values":{},"effective_path":"missing"}))
            } else {
                Ok(Value::Null)
            }
        },
        |_, _| panic!("missing config requested a projection"),
    );
    assert_eq!(failure.err().unwrap(), "missing effective config");
    assert_eq!(requests, [config, base]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn fixed_tree_reservations_materialize_only_the_endpoint_root_rows() {
    let values = BTreeMap::from([
        (
            "config".into(),
            json!({"registries":{"filemap":"map","projects":"projects"},"protocol":{}}),
        ),
        (
            "map".into(),
            json!({"files":[{"path":"literal"}],"reserved_files":[{}],"shards":["fragment"]}),
        ),
        ("fragment".into(), json!({"files":[{"path":"shared"}]})),
    ]);
    for present in [false, true] {
        let mut endpoint = selection::Endpoint {
            values: values.clone(),
            effective_path: "config".into(),
            selection: None,
        };
        let entries = if present {
            json!({"solution":{"mode":"100644"}})
        } else {
            json!({})
        };
        selection::resolve_reservations(&mut endpoint, || Ok(entries), |request, _| {
            assert_eq!(request["documents"]["map"], values["map"]);
            assert_eq!(request["projects_path"], "projects");
            let mut rows = vec![json!({"path":"literal"}),json!({"path":"shared"})];
            let mut origins = json!({"literal":{"path":"map","pointer":"/files/0"},"shared":{"path":"fragment","pointer":"/files/0"}});
            if present {
                assert_eq!(request["tree"], json!({"solution":"100644"}));
                rows.push(json!({"path":"solution"}));
                origins["solution"] = json!({"path":"map","pointer":"/reserved_files/0"});
            } else {
                assert_eq!(request["tree"], json!({}));
            }
            Ok(json!({"filemap":{"files":rows},"file_origins":origins}))
        }).unwrap();
        let expected = if present {
            json!([{"path":"literal"},{"path":"solution"}])
        } else {
            json!([{"path":"literal"}])
        };
        assert_eq!(
            endpoint.values["map"],
            json!({"files":expected,"shards":["fragment"]})
        );
        assert_eq!(endpoint.values["fragment"], values["fragment"]);
        selection::resolve_reservations(
            &mut endpoint,
            || panic!("plain root requested a tree"),
            |_, _| panic!("plain root requested projection"),
        )
        .unwrap();
    }
}
