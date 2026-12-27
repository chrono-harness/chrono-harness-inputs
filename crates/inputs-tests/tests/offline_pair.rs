#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
fn offline_originals_preserve_missing_field_order_and_reuse_only_matches() {
    use crate::policy::{admit_existing_snapshot, captured_reference, reusable_blob};
    let absent = captured_reference(true, None, None, None, "inline");
    assert(absent == Ok::<Option<(&str, &str, u64)>, String>(None));
    let inline = captured_reference(false, None, None, None, "inline");
    assert(inline matches Err(e) && e@ == "inline"@);
    let digest = captured_reference(false, Some("blob"), None, None, "inline");
    assert(digest matches Err(e) && e@ == "missing captured file digest"@);
    let length = captured_reference(false, Some("blob"), Some("hash"), None, "inline");
    assert(length matches Err(e) && e@ == "missing captured file length"@);
    let complete = captured_reference(false, Some("blob"), Some("hash"), Some(0), "inline");
    assert(complete matches Ok(Some((p,d,n))) && p@ == "blob"@ && d@ == "hash"@ && n == 0);
    let missing = reusable_blob(None, "hash", 0);
    let reused = reusable_blob(Some(("hash".to_string(), 0)), "hash", 0);
    let conflict = reusable_blob(Some(("hash".to_string(), 1)), "hash", 0);
    assert(missing == Ok::<bool, String>(false));
    assert(reused == Ok::<bool, String>(true));
    assert(conflict.is_err());
    let replay = admit_existing_snapshot(&[10u8, 0], &[10u8, 0]);
    let overwrite = admit_existing_snapshot(&[10u8, 0], &[10u8, 1]);
    assert(replay.is_ok() && overwrite.is_err());
}

fn offline_transport_accepts_only_the_copied_identity() {
    use crate::{composition_result, policy::admit_transported_blob};

    proof {
        reveal_strlit("hash"); reveal_strlit("Hash");
        assert("hash"@[0] != "Hash"@[0]);
    }
    let error = "E_INPUT_BLOB: retained bytes differ from snapshot";
    composition_result(admit_transported_blob(Some("hash"), Some(0), "hash", 0), true, "");
    composition_result(admit_transported_blob(Some("hash"), Some(u64::MAX), "hash", u64::MAX), true, "");
    composition_result(admit_transported_blob(Some("Hash"), Some(42), "hash", 42), false, error);
    composition_result(admit_transported_blob(Some("hash"), Some(42), "hash", 43), false, error);
    composition_result(admit_transported_blob(None, Some(42), "hash", 42), false, error);
    composition_result(admit_transported_blob(Some("hash"), None, "hash", 42), false, error);
}
}

#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{fs, process::Command};

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_entry_validation_stops_on_the_first_failure() {
    use chrono_inputs::retained_shape::validate_entries;
    use std::cell::Cell;
    let calls = Cell::new(0);
    let step = |index: usize| {
        calls.set(calls.get() + 1);
        match index {
            0 | 1 => Ok(index + 1),
            2 => Err("rejected row".to_string()),
            _ => panic!("continued after the first error"),
        }
    };
    assert_eq!(validate_entries(0, 0, step), Ok(0));
    assert_eq!(calls.get(), 0);
    assert_eq!(validate_entries(0, 2, step), Ok(2));
    assert_eq!(calls.get(), 2);
    assert_eq!(validate_entries(0, 4, step), Err("rejected row".into()));
    assert_eq!(calls.get(), 5);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn os_arguments_preserve_first_invalid_bytes_and_both_indices() {
    use std::{ffi::OsString, os::unix::ffi::OsStringExt, path::Path};
    let args = [
        OsString::from("capture"),
        OsString::from_vec(vec![255, 1]),
        OsString::from_vec(vec![254]),
    ];
    let failure = chrono_inputs::run_os(Path::new("."), &args).unwrap_err();
    let record: Value = serde_json::from_str(&failure).unwrap();
    assert_eq!(record["event"], "cli.invalid_argument");
    assert_eq!(record["error"]["error"]["code"], "E_USAGE");
    assert_eq!(
        record["error"]["error"]["context"],
        json!({"argument_bytes":[255,1],"argument_index":1,"argv_index":2})
    );
}

#[cfg(not(verus_keep_ghost))]
#[path = "../../inputs/src/main.rs"]
#[allow(dead_code)]
mod cli;

#[cfg(not(verus_keep_ghost))]
#[test]
fn export_preserves_the_full_response_and_validates_empty_stdin_before_capture() {
    use chrono_bulk::{ENV, Exchange, Receiver};
    let text = format!("{{\"result\":\"{}\"}}\n", "a".repeat(1_048_576));
    let mut raw = Vec::new();
    cli::export_reply(None, &b""[..], &mut raw, || Ok(text.clone())).unwrap();
    assert_eq!(raw, text.as_bytes());
    for operation in ["capture", "capture-delta", "pair", "compose"] {
        let call = Exchange::new(operation, b"", 80, 1_048_576, 0, 2_097_152).unwrap();
        let mut env = std::collections::BTreeMap::new();
        call.configure(&mut env);
        let peer = || Receiver::parse(operation, &env[ENV], 0, 2_097_152).unwrap();
        let mut wire = Vec::new();
        assert!(
            cli::export_reply(Some(peer()), &b"x"[..], &mut wire, || panic!(
                "unexpected export"
            ))
            .is_err()
        );
        assert!(wire.is_empty());
        cli::export_reply(Some(peer()), &b""[..], &mut wire, || Ok(text.clone())).unwrap();
        assert_eq!(wire.len(), 80);
        assert_eq!(call.finish(wire).unwrap(), raw);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn logging_waits_for_eof_and_requires_confirmation_of_the_work_status() {
    use std::{
        cell::{Cell, RefCell},
        io::{self, Write},
        os::unix::process::ExitStatusExt,
        process::ExitStatus,
    };
    struct Sink<'a> {
        data: &'a RefCell<Vec<u8>>,
        closed: &'a Cell<bool>,
        fail: bool,
    }
    impl Write for Sink<'_> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            if self.fail {
                return Err(io::Error::other("log pipe"));
            }
            self.data.borrow_mut().extend_from_slice(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    impl Drop for Sink<'_> {
        fn drop(&mut self) {
            self.closed.set(true);
        }
    }
    let root = std::path::Path::new("/mock host");
    let run = |operation: &str, ready: &[u8], fail: bool, exit: i32| {
        let bytes = RefCell::new(Vec::new());
        let closed = Cell::new(false);
        let waited = Cell::new(false);
        let outcome = cli::logged_cli(root, root, &[operation.into()], |cmd| {
            assert_eq!(cmd.get_program(), "chrono-diagnostics");
            let args = cmd
                .get_args()
                .map(|s| s.to_str().unwrap())
                .collect::<Vec<_>>();
            assert_eq!(
                args,
                [
                    "cli-events-v1",
                    "/mock host",
                    "chrono-inputs",
                    operation,
                    &std::process::id().to_string()
                ]
            );
            Ok((
                Sink {
                    data: &bytes,
                    closed: &closed,
                    fail,
                },
                ready,
                || {
                    assert!(closed.get());
                    waited.set(true);
                    if exit < 0 {
                        return Err(io::Error::other("wait"));
                    }
                    Ok(ExitStatus::from_raw(exit << 8))
                },
            ))
        });
        assert!(waited.get());
        (outcome, String::from_utf8(bytes.into_inner()).unwrap())
    };
    let ready = b"{\"ready\":true}\n";
    assert_eq!(
        run("--version", ready, false, 0),
        (Ok(0), "{\"exit_code\":0}\n".into())
    );
    for wire in [
        b"".as_slice(),
        b"?",
        b"{\"ready\":false}\n",
        b"{\"ready\":true,\"extra\":1}\n",
    ] {
        assert_eq!(
            run("--version", wire, false, 0),
            (
                Err("chrono-diagnostics did not open the CLI log".into()),
                String::new()
            )
        );
    }
    let error = "{\"diagnostic\":\"E_USAGE: unknown command\"}\n{\"exit_code\":2}\n";
    assert_eq!(run("unknown", ready, false, 2), (Ok(2), error.into()));
    let (mismatch, frames) = run("unknown", ready, false, 0);
    assert!(mismatch.unwrap_err().ends_with("after 2"));
    assert_eq!(frames, error);
    for command in ["unknown", "--version"] {
        assert_eq!(
            run(command, ready, true, 0),
            (Err("log pipe".into()), String::new())
        );
        assert_eq!(
            run(command, ready, true, -1),
            (Err("wait".into()), String::new())
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn version_reports_closed_stdout_as_an_output_error() {
    use std::{
        io::{ErrorKind, Write, pipe},
        process::Stdio,
    };

    let fixture = tempfile::tempdir().unwrap();
    let version = || {
        let mut command = Command::new(
            std::env::var_os("CHRONO_INPUTS_BIN")
                .expect("check.sh supplies the built inputs binary"),
        );
        command
            .current_dir(fixture.path())
            .env_clear()
            .arg("--version");
        command
    };
    let normal = version().output().unwrap();
    assert!(normal.status.success(), "{normal:?}");
    let manifest: toml::Table = include_str!("../../inputs/Cargo.toml").parse().unwrap();
    let expected_version = manifest["package"]["version"].as_str().unwrap();
    assert_eq!(
        normal.stdout,
        format!("chrono-inputs {expected_version}\n").as_bytes()
    );
    assert!(normal.stderr.is_empty());

    let (reader, mut writer) = pipe().unwrap();
    drop(reader);
    let cause = writer.write_all(b"probe").unwrap_err();
    assert_eq!(cause.kind(), ErrorKind::BrokenPipe);
    let failed = version().stdout(Stdio::from(writer)).output().unwrap();
    assert_eq!(failed.status.code(), Some(2), "{failed:?}");
    assert_eq!(
        String::from_utf8(failed.stderr).unwrap(),
        format!("E_OUTPUT: stdout: {cause}\n")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn pairs_stored_inputs_with_an_empty_tool_search_path() {
    let fixture = tempfile::tempdir().unwrap();
    let root = fixture.path();
    let bytes = b"offline input\0\xff";
    let digest = "c168483cfd5092329b33e18921c9911d828ad34b1b94c376e0dcab35cde50d46";
    let blob = format!(".chrono-harness/state/inputs/blobs/{digest}");
    let snapshot = |endpoint: &str, oid: &str| {
        let host = root.join(endpoint);
        fs::create_dir_all(host.join(&blob).parent().unwrap()).unwrap();
        fs::write(host.join(&blob), bytes).unwrap();
        let value = json!({"schema":"chrono-input-snapshot/v2", "commit":oid, "config_path":"config.json",
            "config_digest":"2".repeat(64), "environment":{}, "files":{
                "sdk":{"blob":blob,"sha256":digest,"length":bytes.len()}, "optional":{"absent":true}}});
        fs::write(
            host.join(".chrono-harness/state/input.json"),
            value.to_string(),
        )
        .unwrap();
        value
    };
    let base = snapshot("base", &"a".repeat(40));
    let candidate = snapshot("candidate", &"b".repeat(40));
    let destination = root.join("destination");
    fs::create_dir(&destination).unwrap();
    let run = |output: &str| {
        Command::new(
            std::env::var_os("CHRONO_INPUTS_BIN")
                .expect("check.sh supplies the built inputs binary"),
        )
        .current_dir(root)
        .env_clear()
        .env("PATH", "")
        .env("HOME", root)
        .args([
            "pair",
            "--host-root",
            "destination",
            "--base-root",
            "base",
            "--candidate-root",
            "candidate",
            "--base-snapshot",
            ".chrono-harness/state/input.json",
            "--candidate-snapshot",
            ".chrono-harness/state/input.json",
            "--output",
            output,
        ])
        .output()
        .unwrap()
    };
    let pair = ".chrono-harness/state/pair.json";
    let result = run(pair);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let expected = serde_json::to_vec(&json!({"base":base,"candidate":candidate})).unwrap();
    assert_eq!(fs::read(destination.join(pair)).unwrap(), expected);
    assert_eq!(fs::read(destination.join(&blob)).unwrap(), bytes);
    assert!(run(pair).status.success());
    let occupied = ".chrono-harness/state/occupied.json";
    fs::write(destination.join(occupied), b"keep").unwrap();
    let conflict = run(occupied);
    assert_eq!(conflict.status.code(), Some(2));
    assert!(conflict.stderr.starts_with(b"E_SNAPSHOT_EXISTS:"));
    assert_eq!(fs::read(destination.join(occupied)).unwrap(), b"keep");
    for (bad, reason) in [
        ("outside", "E_INPUT_PATH:"),
        (
            ".chrono-harness/state/missing/target",
            "E_INPUT_OUTPUT_PARENT:",
        ),
        (
            ".chrono-harness/state/inputs/staging/target",
            "E_INPUT_PATH:",
        ),
    ] {
        let denied = run(bad);
        assert_eq!(denied.status.code(), Some(2), "{denied:?}");
        assert!(denied.stderr.starts_with(reason.as_bytes()), "{denied:?}");
        assert!(!destination.join(bad).exists());
    }

    // Replaying into a read-only blob directory exercises the hot path.
    // Snapshot output remains writable in its separately registered location.
    use std::os::unix::fs::PermissionsExt;
    let directory = destination.join(&blob).parent().unwrap().to_owned();
    let permissions = fs::metadata(&directory).unwrap().permissions();
    fs::set_permissions(&directory, fs::Permissions::from_mode(0o555)).unwrap();
    let replay = run(".chrono-harness/state/replay.json");
    fs::set_permissions(&directory, permissions).unwrap();
    assert!(replay.status.success(), "{replay:?}");
    assert_eq!(
        fs::read(destination.join(".chrono-harness/state/replay.json")).unwrap(),
        expected
    );

    let rejected = ".chrono-harness/state/rejected.json";
    let reject_identity = || {
        let result = run(rejected);
        assert_eq!(result.status.code(), Some(2), "{result:?}");
        assert_eq!(
            result.stderr,
            b"E_INPUT_BLOB: retained bytes differ from snapshot\n"
        );
        assert!(!destination.join(rejected).exists());
    };
    let candidate_blob = root.join("candidate").join(&blob);
    let mut replacement = bytes.to_vec();
    replacement[0] ^= 1;
    fs::write(&candidate_blob, replacement).unwrap();
    reject_identity();
    fs::write(candidate_blob, bytes).unwrap();

    let candidate_path = root.join("candidate/.chrono-harness/state/input.json");
    let mut wrong_length = candidate.clone();
    wrong_length["files"]["sdk"]["length"] = json!(bytes.len() + 1);
    fs::write(&candidate_path, wrong_length.to_string()).unwrap();
    reject_identity();
    let mut linux = candidate.clone();
    linux["schema"] = json!("chrono-input-snapshot/v3");
    linux["effective_config_path"] = json!("linux.json");
    linux["selection"] = json!({"schema":"chrono-registry-selection/v1","path":"config.json","config_path":"linux.json","platform":"linux-x86_64"});
    let mut record = linux["files"]
        .as_object_mut()
        .unwrap()
        .remove("sdk")
        .unwrap();
    record["system_alias"] = json!({"platform":"linux-x86_64","resolved":"/usr/bin/gcc",
        "links":[{"path":"/usr/bin/cc","target":"gcc"}]});
    linux["files"]["native-compiler"] = record;
    linux["files"]["native-compiler"]["length"] = json!(bytes.len() + 1);
    fs::write(&candidate_path, linux.to_string()).unwrap();
    let mismatch = run(rejected);
    assert_eq!(mismatch.status.code(), Some(2));
    assert_eq!(
        mismatch.stderr,
        b"E_INPUT_BLOB: retained bytes differ from snapshot (input native-compiler)\n"
    );
    linux["selection"]["platform"] = json!("macos-aarch64");
    fs::write(&candidate_path, linux.to_string()).unwrap();
    let platform = run(rejected);
    assert_eq!(platform.status.code(), Some(2));
    assert_eq!(
        platform.stderr,
        b"E_INPUT_PATH: invalid system alias at /usr/bin/gcc (input native-compiler)\n"
    );
    fs::write(candidate_path, candidate.to_string()).unwrap();

    let restored = ".chrono-harness/state/restored.json";
    let result = run(restored);
    assert!(result.status.success(), "{result:?}");
    assert_eq!(fs::read(destination.join(restored)).unwrap(), expected);

    let mut inline = base;
    inline["files"] = json!({"a":{"bytes":[0,255]}});
    let base_path = root.join("base/.chrono-harness/state/input.json");
    fs::write(&base_path, inline.to_string()).unwrap();
    let result = run(rejected);
    assert_eq!(result.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&result.stderr)
            .contains("E_INPUT_BLOB: pair requires captured blob references")
    );

    // Admit the entire snapshot before importing even its first file.
    inline["files"]["z"] = json!({"absent":false});
    fs::write(base_path, inline.to_string()).unwrap();
    let result = run(rejected);
    assert_eq!(result.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&result.stderr).contains("E_INPUT_BLOB: absent must be true"));
    assert!(!destination.join(rejected).exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn snapshot_versions_reject_inconsistent_selectors_and_malformed_file_addresses() {
    let mut snapshot = json!({
        "schema":"chrono-input-snapshot/v3", "commit":"c".repeat(40),
        "config_path":"selector.json", "config_digest":"d".repeat(64),
        "effective_config_path":"host.json", "selection":{
            "schema":"chrono-registry-selection/v1", "path":"selector.json",
            "config_path":"host.json", "registry_path":"release.json", "platform":"test-platform"
        },
        "environment":{"ABSENT":null,"EMPTY":""}, "files":{"optional":{"absent":true}}
    });
    let admit = chrono_inputs::test_support::snapshot_shape;
    assert!(admit(&snapshot).is_ok());
    let mut no_registry = snapshot.clone();
    no_registry["selection"]
        .as_object_mut()
        .unwrap()
        .remove("registry_path");
    admit(&no_registry).unwrap();
    no_registry["selection"]["registry_path"] = Value::Null;
    assert_eq!(
        admit(&no_registry).unwrap_err(),
        "E_INPUT_SNAPSHOT: selector registry path must be a string"
    );
    let mut extra = snapshot.clone();
    extra["surplus"] = json!(true);
    assert_eq!(
        admit(&extra).unwrap_err(),
        "E_INPUT_SNAPSHOT: unknown field surplus"
    );
    extra.as_object_mut().unwrap().remove("commit");
    extra.as_object_mut().unwrap().remove("files");
    assert_eq!(
        admit(&extra).unwrap_err(),
        "E_INPUT_SNAPSHOT: missing field commit"
    );
    let mut aliases = snapshot.clone();
    aliases["files"]["optional"] = json!({"blob":".chrono-harness/state/file",
        "sha256":"f".repeat(64),"length":0,"system_alias":{}});
    let alias_error = admit(&aliases).unwrap_err();
    assert!(alias_error.ends_with(" (input optional)"), "{alias_error}");
    aliases["environment"]["EMPTY"] = json!(1);
    let invalid_env = admit(&aliases).unwrap_err();
    assert_eq!(
        invalid_env,
        "E_INPUT_SNAPSHOT: environment values must be strings or null"
    );
    for (pointer, invalid) in [
        ("/schema", json!("chrono-input-snapshot/v2")),
        ("/selection/path", json!("wrong.json")),
        ("/selection/config_path", json!("other.json")),
        ("/selection/platform", json!("  ")),
        ("/selection/registry_path", json!("../bad")),
        ("/environment/ABSENT", json!(0)),
        ("/files/optional", json!({"absent":true,"bytes":[]})),
        (
            "/files/optional",
            json!({"blob":"../bad","sha256":"f".repeat(64),"length":0}),
        ),
        (
            "/files/optional",
            json!({"blob":".chrono-harness/state/file","sha256":"bad","length":0}),
        ),
        (
            "/files/optional",
            json!({"blob":".chrono-harness/state/file","sha256":"f".repeat(64),"length":-1}),
        ),
    ] {
        let mut modified = snapshot.clone();
        *modified.pointer_mut(pointer).unwrap() = invalid;
        assert!(admit(&modified).is_err(), "{pointer}");
    }
    let object = snapshot.as_object_mut().unwrap();
    object.remove("selection");
    object.remove("effective_config_path");
    snapshot["schema"] = json!("chrono-input-snapshot/v2");
    assert!(admit(&snapshot).is_ok());
    snapshot["schema"] = json!("chrono-input-snapshot/v1");
    assert_eq!(
        admit(&snapshot).unwrap_err(),
        "E_INPUT_SNAPSHOT: absence requires snapshot v2"
    );
    snapshot["files"] = json!({"inline":{"bytes":[0,255]}});
    assert!(admit(&snapshot).is_ok());
    snapshot["files"]["inline"]["bytes"] = json!([256]);
    assert_eq!(
        admit(&snapshot).unwrap_err(),
        "E_INPUT_BLOB: invalid retained byte array"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_environment_validates_keys_before_credential_redaction_and_missing_values() {
    use chrono_inputs::test_support::bind_environment;
    use std::collections::BTreeSet;
    let credentials = BTreeSet::from(["ACCESS".to_owned()]);
    let mut config = json!({"environment":{
        "values":{"FIXED":"literal"},"inherit":["ACCESS","USER_SETTING"]
    }});
    let bind = |values: Value| bind_environment(&credentials, &config, &values);
    bind(json!({"ACCESS":null,"USER_SETTING":"","FIXED":"literal"})).unwrap();
    bind(json!({"ACCESS":null,"USER_SETTING":null})).unwrap();
    assert_eq!(
        bind(json!({"EXTRA":"value"})).unwrap_err(),
        "unregistered retained environment variable EXTRA"
    );
    for values in [json!({}), json!({"ACCESS":"exposed"})] {
        assert_eq!(
            bind(values).unwrap_err(),
            "acquisition credentials cannot be retained as business environment inputs"
        );
    }
    assert_eq!(
        bind(json!({"ACCESS":null})).unwrap_err(),
        "missing retained environment variable USER_SETTING"
    );
    config["environment"]["inherit"] = json!(["ACCESS", "ACCESS"]);
    assert_eq!(
        bind_environment(&credentials, &config, &json!({})).unwrap_err(),
        "duplicate ID ACCESS"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn collection_preserves_shared_originals_and_checks_each_acquisition_job() {
    use chrono_inputs::composition::project_job_environment;
    let mut config = json!({"canonical_check":{"inputs":{"ci":{"operation":"prepare.ci"},"local":{"operation":"worktree.capture"}}},
        "environment":{"values":{}},"input_closure":{"bindings":[
            {"consumer":"operation:prepare.ci","inputs":["environment:GITHUB_JOB"]},
            {"consumer":"operation:worktree.capture","inputs":["environment:GITHUB_JOB"]}]}});
    let map = json!({"project_edges":[{"from":"environment:GITHUB_JOB","to":"operation:prepare.ci"},
        {"from":"environment:GITHUB_JOB","to":"operation:worktree.capture"}]});
    let path = ".chrono-harness/ci-config.json";
    let setup = json!({"CHRONO_CHECK_SOURCE":"ci","GITHUB_JOB":"unit_setup","PATH":"/fixed","FEATURE":"selected"});
    let copier = json!({"CHRONO_CHECK_SOURCE":"ci","GITHUB_JOB":"unit_copier","PATH":"/fixed","FEATURE":"selected"});
    let project = |cfg: &Value, map: &Value, original: &Value, job: &str| {
        let mut environment = original.clone();
        project_job_environment(cfg, Some(map), path, &mut environment, job, "aggregate")?;
        Ok::<_, String>(environment)
    };
    assert!(project(&config, &map, &setup, "unit_copier").is_err());
    let collected = project(&config, &map, &setup, "unit_setup").unwrap();
    assert_eq!(
        collected,
        project(&config, &map, &copier, "unit_copier").unwrap()
    );
    assert_eq!(collected["GITHUB_JOB"], "aggregate");
    let mut different = copier.clone();
    different["PATH"] = json!("/other");
    assert_ne!(
        collected,
        project(&config, &map, &different, "unit_copier").unwrap()
    );
    for source in [json!("local"), json!(null)] {
        let mut original = setup.clone();
        original["CHRONO_CHECK_SOURCE"] = source;
        assert_eq!(
            project(&config, &map, &original, "unit_setup").unwrap(),
            original
        );
    }
    let mut extra = map.clone();
    extra["configuration_edges"] = json!({"configurations":[{"config":path,"edges":[
        {"from":"environment:GITHUB_JOB","to":"operation:publish"}]}]});
    assert_eq!(
        project(&config, &extra, &setup, "unit_setup").unwrap(),
        setup
    );
    let mut fixed = config.clone();
    fixed["environment"]["values"]["GITHUB_JOB"] = json!("unit_setup");
    assert_eq!(project(&fixed, &map, &setup, "unit_setup").unwrap(), setup);
    config["input_closure"]["bindings"]
        .as_array_mut()
        .unwrap()
        .push(json!({"consumer":"project:application","inputs":["environment:GITHUB_JOB"]}));
    assert_eq!(project(&config, &map, &setup, "unit_setup").unwrap(), setup);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn collection_checks_all_project_and_effective_consumers_before_replacing_a_job() {
    use chrono_inputs::composition::project_job_environment;
    let config = json!({
        "canonical_check":{"inputs":{"ci":{"operation":"capture"}}},
        "input_closure":{"bindings":[
            {"consumer":"operation:capture","inputs":["environment:GITHUB_JOB"]}
        ]}
    });
    let original = json!({"GITHUB_JOB":"unit","PATH":"original"});
    let conflict = json!({"from":"environment:GITHUB_JOB","to":"operation:ship"});
    let mut map = json!({
        "project_edges":[{"from":"environment:PATH","to":"operation:ship"}],
        "configuration_edges":{"configurations":[
            {"config":"other","edges":[conflict]},
            {"config":"active","edges":[{"from":"environment:GITHUB_JOB","to":"operation:capture"}]}
        ]}
    });
    let project = |cfg: &Value, edges: Option<&Value>| {
        let mut env = original.clone();
        project_job_environment(cfg, edges, "active", &mut env, "unit", "collect").unwrap();
        env
    };
    assert_eq!(project(&config, None), original);
    let mut unbound = config.clone();
    unbound["input_closure"]["bindings"] = json!([]);
    assert_eq!(project(&unbound, Some(&map)), original);
    assert_eq!(
        project(&config, Some(&map)),
        json!({"GITHUB_JOB":"collect","PATH":"original"})
    );
    let mut shared = map.clone();
    shared["project_edges"]
        .as_array_mut()
        .unwrap()
        .push(conflict.clone());
    assert_eq!(project(&config, Some(&shared)), original);
    map["configuration_edges"]["configurations"][1]["edges"]
        .as_array_mut()
        .unwrap()
        .push(conflict);
    assert_eq!(project(&config, Some(&map)), original);
    let mut missing = json!({"PATH":"original"});
    assert_eq!(
        project_job_environment(
            &config,
            Some(&json!({})),
            "active",
            &mut missing,
            "unit",
            "collect"
        ),
        Err("E_COMPOSE_ENVIRONMENT: candidate or base job differs from its unit original".into())
    );
    assert_eq!(missing, json!({"PATH":"original"}));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn job_manifest_requires_a_distinct_registered_source_for_each_unit() {
    use chrono_inputs::composition::{Manifest, admit_jobs};
    let config = json!({"execution_units":{"units":{"setup":{},"copier":{}}}});
    let template = json!({"schema":"chrono-input-composition/v1","collection_job":"aggregate","sources":[
        {"pair":{"path":"a","sha256":"first"},"unit_job":{"unit":"setup","job":"unit_setup"}},
        {"pair":{"path":"b","sha256":"second"},"unit_job":{"unit":"copier","job":"unit_copier"}}]});
    let validate = |value| {
        let manifest: Manifest = serde_json::from_value(value).unwrap();
        admit_jobs(&manifest, &config)
    };
    validate(template.clone()).unwrap();
    let mut empty = template.clone();
    empty["collection_job"] = json!("");
    assert_eq!(
        validate(empty).unwrap_err(),
        "E_COMPOSE_ENVIRONMENT: empty collection job"
    );
    let mut anonymous = template.clone();
    anonymous["collection_job"] = Value::Null;
    anonymous["sources"][0]["unit_job"] = Value::Null;
    anonymous["sources"][1]["unit_job"] = Value::Null;
    validate(anonymous).unwrap();
    for (pointer, value) in [
        ("/sources/1/unit_job/unit", json!("setup")),
        ("/sources/1/unit_job/unit", json!("unknown")),
        ("/sources/1/unit_job/job", json!("unit_setup")),
        ("/sources/1/pair/sha256", json!("first")),
        ("/sources/0/unit_job", serde_json::Value::Null),
        ("/collection_job", json!("unit_setup")),
        ("/collection_job", serde_json::Value::Null),
    ] {
        let mut invalid = template.clone();
        *invalid.pointer_mut(pointer).unwrap() = value;
        assert!(validate(invalid).is_err(), "{pointer}");
    }
}
