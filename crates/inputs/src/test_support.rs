#[cfg(not(verus_keep_ghost))]
mod native {
    pub use crate::artifacts::{exchange, recover_entries};
    pub use crate::command::{CommandSpec, run_with};
    pub use crate::delta_capture::{checkout_views, required_inputs};
    pub use crate::files::clone_unavailable;
    type GitReply =
        fn(&std::process::Command, serde_json::Value) -> Result<serde_json::Value, String>;
    type ToolReply =
        fn(&std::path::Path, &CommandSpec, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>), String>;
    type ArtifactCommand = fn(&std::process::Command, Option<i32>) -> std::process::Command;
    thread_local! {
        pub static ARTIFACT_COMMAND: std::cell::Cell<Option<ArtifactCommand>> = const { std::cell::Cell::new(None) };
        pub static ARTIFACT_REPLY: std::cell::Cell<Option<fn(&std::path::Path, serde_json::Value) -> Result<serde_json::Value, String>>> = const { std::cell::Cell::new(None) };
        pub static GIT_REPLY: std::cell::Cell<Option<GitReply>> = const { std::cell::Cell::new(None) };
        pub static TOOL_REPLY: std::cell::Cell<Option<ToolReply>> = const { std::cell::Cell::new(None) };
        pub static RESERVE_ERROR: std::cell::Cell<Option<std::io::Error>> = const { std::cell::Cell::new(None) };
        pub static NO_CLONE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }
    pub use crate::files::{SdkAlias, canonical, copy_hashed, json, observe_file, sha256};
    pub use crate::selection::{
        CaptureScope, DeltaScope, Endpoint, EndpointView, capture_plan, capture_plan_from,
        collection_inputs, exchange_views, git_conversation, resolve_reservations, selected_tests,
        session_result, verify_base_checkout, verify_base_files,
    };
    pub use crate::snapshot::{bind_environment, snapshot_shape};

    pub fn read_composition_manifest(
        root: &std::path::Path,
        path: &str,
        reply: fn(&std::path::Path, serde_json::Value) -> Result<serde_json::Value, String>,
    ) -> Result<(Vec<u8>, crate::composition::Manifest), String> {
        let mut store = crate::Store::open(root)?;
        store.responder = Some(reply);
        crate::composition::manifest(&store, path)
    }

    pub fn store_with_policy(
        root: &std::path::Path,
        input: &std::path::Path,
        reply: fn(&std::path::Path, serde_json::Value) -> Result<serde_json::Value, String>,
    ) -> Result<serde_json::Value, String> {
        let mut store = crate::Store::open(root)?;
        store.responder = Some(reply);
        let stored = crate::store(&store, input)?;
        store.release_stage()?;
        Ok(stored)
    }

    pub fn produce_snapshot(
        root: &std::path::Path,
        primary: &str,
        value: serde_json::Value,
        reply: fn(&std::path::Path, serde_json::Value) -> Result<serde_json::Value, String>,
    ) -> Result<crate::Produced, String> {
        let mut store = crate::Store::open(root)?;
        store.responder = Some(reply);
        crate::Produced::new(&store, primary, value)
    }

    pub fn export_snapshot(
        value: &crate::Produced,
        consumer: Option<&str>,
    ) -> Result<serde_json::Value, String> {
        crate::export(value, consumer)
    }

    pub fn originals(values: &[&serde_json::Value]) -> Vec<String> {
        crate::custody::blobs(values.iter().copied())
    }

    pub fn delivery(
        value: u8,
        write: impl FnOnce(&u8) -> Result<(), String>,
        dependencies: impl FnOnce(&u8) -> Result<(), String>,
        handoff: impl FnOnce(u8) -> Result<u8, String>,
    ) -> Result<u8, String> {
        crate::deliver_snapshot(value, write, dependencies, handoff)
    }

    pub use crate::InputKind;
    pub fn primary_path<'a>(
        kind: InputKind,
        output: &'a str,
        receipt: impl FnOnce() -> Result<&'a str, String>,
    ) -> Result<&'a str, String> {
        crate::primary_export(kind, output, receipt)
    }

    pub fn retention_round_trip(
        root: &std::path::Path,
        reply: fn(&std::path::Path, serde_json::Value) -> Result<serde_json::Value, String>,
        bytes: &[u8],
    ) -> Result<(bool, bool), String> {
        let mut store = crate::Store::open(root)?;
        store.responder = Some(reply);
        let accepted = store.accepts("snapshot")?;
        store.retain("original")?;
        store.dependencies("snapshot", &["original".into()])?;
        let published = store.publish_text("snapshot", bytes, serde_json::Value::Null)?;
        Ok((accepted, published))
    }

    pub fn retention_session(root: &std::path::Path, stage: bool) -> Result<bool, String> {
        let store = crate::Store::open(root)?;
        if stage {
            store.stage_directory()?;
        }
        let result = store.accepts("snapshot").and_then(|accepted| {
            store.retain("original")?;
            Ok(accepted)
        });
        store.release_stage()?;
        result
    }

    pub fn with_local_stage(
        root: &std::path::Path,
        length: u64,
        write: impl FnOnce(&mut dyn std::io::Write) -> Result<(String, u64), String>,
    ) -> Result<(), String> {
        let store = crate::Store::open(root)?;
        crate::custody::StagedBlob::write(&store, length, |file| write(file))?;
        store.release_stage()
    }

    pub fn transfer_stages(
        root: &std::path::Path,
        reply: fn(&std::path::Path, serde_json::Value) -> Result<serde_json::Value, String>,
    ) -> Result<(), String> {
        let mut store = crate::Store::open(root)?;
        store.responder = Some(reply);
        for key in ["a", "b"] {
            let (stage, digest, size) = crate::custody::StagedBlob::copy_original(
                &store,
                3,
                &serde_json::Value::Null,
                key,
                None,
            )?;
            crate::publish_blob(&store, &stage.path, digest, size)?;
        }
        store.release_stage()
    }

    pub fn capture_with_plan(
        root: &std::path::Path,
        config: &str,
        commit: &str,
        output: &str,
        endpoint: &Endpoint,
        scope: CaptureScope<'_>,
        invoke: impl FnMut(
            &crate::command::CommandSpec,
            &[u8],
        ) -> Result<(i32, Vec<u8>, Vec<u8>), String>,
    ) -> Result<crate::Produced, String> {
        let root = crate::Store::open(root)?;
        crate::capture_endpoint(
            &root, config, commit, output, endpoint, scope, None, None, invoke,
        )
    }
}
#[cfg(not(verus_keep_ghost))]
pub use native::*;

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, vpanic as panic};

#[cfg(verus_keep_ghost)]
verus! {
fn composition_jobs_and_aliases_preserve_original_evidence() {
    use super::policy::composition::*;
    if job_scope(Some("ci"), None::<&u8>, Some(&2u8), false).is_some()
        || job_scope(Some("ci"), Some(&1u8), Some(&2u8), true).is_some()
        || job_binding(false, true, false) || !job_binding(false, true, true)
        || acquisition_edge(true, false) || !acquisition_edge(false, false)
        || acquisition_binding(true, true, false, true).is_ok() { panic!(); }
    let untouched = project_identity(false, Some("other"), "unit");
    let replace = project_identity(true, Some("unit"), "unit");
    let mismatch = project_identity(true, None, "unit");
    assert(untouched == Ok::<bool, &str>(false) && replace == Ok::<bool, &str>(true) && mismatch.is_err());
    if job_identity(Some("collect"), Some("unit"), true, true, true, false).is_ok()
        || job_identity(Some("collect"), Some("collect"), true, true, true, true).is_ok()
        || job_identity(None, None, false, false, false, false).is_err()
        || !include_import(false, false) || include_import(false, true)
        || admitted_endpoint(true, false) || !admitted_endpoint(false, false)
        || admit_alias_evidence(true, true, false, true).is_ok()
        || admit_alias_evidence(true, false, false, false).is_ok() { panic!(); }
    let checked = sdk_evidence(Some(1u8), None, |_: u8, _: u8| -> (ok: bool) requires false, { true });
    let unpublished = deliver_composition(1u8,
        |_: &u8| -> (r: Result<(), String>) ensures r.is_ok(), { Ok(()) },
        |_: &u8| -> (r: Result<(), String>) ensures r matches Err(e) && e@ == "unretained"@,
            { Err("unretained".to_string()) },
        |_: &u8| -> (r: Result<(), String>) requires false, { Ok(()) },
        |_: ()| -> (r: Result<(), String>) { Ok(()) },
        |value: u8| -> (r: Result<u8, String>) requires false, { Ok(value) });
    assert(!checked);
    assert(unpublished matches Err(e) && e@ == "unretained"@);
}

fn capture_origin_and_export_requirements() {
    use super::policy::{CaptureSource, InputKind, Selection, capture_source, dispatch, endpoint_index,
        export_policy, live_selection, release_base, release_scope, require_units};
    use super::policy::composition::CompositionEndpoint;
    let system = capture_source(Some(&1u8), Some(&2u8), true, Some(4));
    let sdk = capture_source(None::<&u8>, Some(&2u8), true, Some(4));
    let ordinary = capture_source(None::<&u8>, None::<&u8>, false, Some(2));
    assert(system is System && sdk is Sdk && ordinary is Observed);
    if live_selection(&Selection::Collect).is_ok() || require_units(None).is_ok()
        || require_units(Some(false)).is_ok() || require_units(Some(true)).is_err()
        || endpoint_index(CompositionEndpoint::Candidate) != 1
        || endpoint_index(CompositionEndpoint::Base) != 0 { panic!(); }
    let adopted = || -> (r: Result<bool, String>) ensures r == Ok::<bool, String>(true), { Ok(true) };
    let skip = || -> (r: Result<bool, String>) requires false, { Ok(false) };
    let unclaimed = export_policy(None, adopted, skip);
    let blank = export_policy(Some(false), skip, skip);
    let accepted = export_policy(Some(true), skip, adopted);
    assert(unclaimed.is_err() && blank.is_err() && accepted.is_ok());
    if release_scope(InputKind::Capture, false, true, false).is_ok()
        || release_base("base", "base", Ok("base")).is_ok()
        || release_base("base", "head", Ok("head")).is_ok()
        || release_base("base", "head", Ok("base")).is_err() { panic!(); }
    let unused = || -> (n: u8) requires false, { 0 };
    let selected = dispatch(InputKind::CaptureDelta, unused,
        || -> (n: u8) ensures n == 2, { 2 }, unused, unused);
    assert(selected == 2);
}

fn tool_and_alias_mapping_boundaries() {
    use super::policy::capture_mapping::*;
    let bad = [47u8];
    let good = [120u8, 45, 54];
    assert(!identifier_byte(bad@[0]));
    if identifier(&bad) || identifier(&[46u8, 46]) || !identifier(&good)
        || anchored_program(true, true, false, true)
        || !anchored_program(true, true, true, true) { panic!(); }
    if !xcode_mapping(true, true, true, true, false, true, true, true, Some("clang"), true)
        || xcode_mapping(true, true, true, true, false, true, true, true, Some("cc"), true)
        || sysroot_mapping(Some(4), true, true, false, Some(4), true, true, true, true, true, true, true)
        || !sysroot_mapping(Some(4), true, true, false, Some(3), true, true, true, true, true, true, true)
        || !sysroot_mapping(Some(5), true, true, false, Some(2), false, true, true, false, false, true, true)
        || sysroot_mapping(Some(5), true, true, false, Some(3), true, true, true, true, true, true, true)
        || alias_mapping(true, true, false, false, true, true, true, Some((false, false)))
        || alias_mapping(true, true, false, false, true, true, true, Some((true, true)))
        || !alias_mapping(true, true, false, false, true, true, true, None) { panic!(); }
    let wrong_ids = require_projection(false, Err("version"));
    let wrong_schema = require_projection(true, Ok(false));
    assert(wrong_ids matches Err(e) && e@ == "E_INPUT_SCOPE: capture plan differs from the projected input IDs"@);
    assert(wrong_schema matches Err(e) && e@ == "E_INPUT_SNAPSHOT: capture plan has the wrong snapshot schema"@);
}

fn collection_scope_does_not_expose_credentials_or_route_bad_queries() {
    use super::policy::{DeltaScope, endpoint_operation, inherited_variable, projected_row, response, route_scope};
    let detection = route_scope(DeltaScope::Detector, false);
    let bad = route_scope(DeltaScope::Detector, true);
    let unit = route_scope(DeltaScope::Unit("unit1"), true);
    assert(detection == Ok::<Option<&str>, String>(None) && bad.is_err());
    assert(unit matches Ok(Some(name)) && name@ == "unit1"@);
    let suppressed = inherited_variable(true,
        || -> (r: Result<Option<String>, String>) requires false, { Ok(None) });
    assert(suppressed == Ok::<Option<String>, String>(None));
    let failure = response(-1, || -> (r: Result<u8, String>) requires false, { Ok(0) },
        || -> (e: String) ensures e@ == "failed"@, { "failed".to_string() });
    assert(failure matches Err(e) && e@ == "failed"@);
    if !projected_row(true, true) || projected_row(false, true) || projected_row(true, false)
        || endpoint_operation(false) != "registry-snapshot"
        || endpoint_operation(true) != "checked-out-snapshot" { panic!(); }
}

fn declined_owner_pins_the_second_read_and_pair_failure_stops_publication() {
    use super::policy::{check_source, owner_or_local, required_digest, transfer_reference, transport_pair};
    let first = required_digest(Some("offered"), None);
    let declared = required_digest(None, Some("original"));
    if check_source("changed", 3, 3, first) || check_source("offered", 4, 3, first)
        || !check_source("original", 3, 3, declared) { panic!(); }
    let offered = |_: u8| -> (out: Result<(u8, String, Option<u8>), String>)
        ensures out matches Ok((2, digest, None)) && digest@ == "first"@,
        { Ok((2, "first".to_string(), None)) };
    let fallback = |s: u8, digest: Option<String>| -> (out: Result<u8, String>)
        requires s == 2, digest matches Some(d) && d@ == "first"@,
        ensures out == Ok::<u8, String>(s), { Ok(s) };
    let stored = owner_or_local(true, 1, offered, fallback);
    assert(stored == Ok::<u8, String>(2));
    let none = transfer_reference(None, |_: u8| -> (r: Result<u8, String>) requires false, { Ok(0) });
    assert(none == Ok::<Option<u8>, String>(None));
    let skip = |_: u8, _: u8| -> (out: Result<u8, String>) requires false, { Ok(0) };
    let base = transport_pair(Err("base".to_string()),
        || -> (out: Result<u8, String>) requires false, { Ok(0) }, skip);
    let candidate = transport_pair(Ok(1u8),
        || -> (out: Result<u8, String>) ensures out matches Err(e) && e@ == "candidate"@,
            { Err("candidate".to_string()) }, skip);
    assert(base matches Err(e) && e@ == "base"@);
    assert(candidate matches Err(e) && e@ == "candidate"@);
}

fn custody_requires_release_and_deduplicates_by_content()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    use super::policy::{after_release, retain_reference};
    let denied = after_release(Err("busy".to_string()), || -> (n: u8) requires false, { 0 });
    let ready = after_release(Ok(()), || -> (n: u8) ensures n == 7, { 7 });
    assert(denied matches Err(e) && e@ == "busy"@);
    assert(ready == Ok::<u8, String>(7));
    let mut paths = std::collections::BTreeSet::new();
    retain_reference(&mut paths, None);
    assert(paths@ == Set::<String>::empty());
    let name = "path".to_string();
    retain_reference(&mut paths, Some(name.clone()));
    assert(paths@.contains(name));
    assert(paths.deep_view().contains(name@));
    let ghost previous = paths@;
    retain_reference(&mut paths, Some(name));
    assert(paths@ == previous);
}

fn publication_requires_durable_ownership_before_stage_cleanup() {
    use super::policy::{accept_link, finish_publication, local_snapshot, output_parent};
    let ok = || -> (out: Result<(), String>) ensures out.is_ok(), { Ok(()) };
    let refused = || -> (out: Result<(), String>) ensures out matches Err(e) && e@ == "refused"@,
        { Err("refused".to_string()) };
    let skip = || -> (out: Result<(), String>) requires false, { Ok(()) };
    let present = || -> (out: bool) ensures out, { true };
    let missing = || -> (out: bool) ensures !out, { false };
    let staging = output_parent(true, Some(true), skip);
    let base = output_parent(false, Some(true), skip);
    let other = output_parent(false, Some(false), refused);
    assert(staging.is_err() && base.is_ok() && other.is_err());
    let managed = local_snapshot(true, present, skip, skip);
    let conflict = local_snapshot(false, present, refused, skip);
    let created = local_snapshot(false, missing, skip, ok);
    assert(managed.is_ok() && conflict.is_err() && created.is_ok());
    let reusable = || -> (out: Result<bool, String>) ensures out == Ok::<bool, String>(true), { Ok(true) };
    let mismatch = || -> (out: Result<bool, String>) ensures out == Ok::<bool, String>(false), { Ok(false) };
    let exists_ok = accept_link(Err((true, "exists".to_string())), reusable);
    let exists_bad = accept_link(Err((true, "exists".to_string())), mismatch);
    let denied = accept_link(Err((false, "denied".to_string())), reusable);
    assert(exists_ok.is_ok());
    assert(exists_bad matches Err(e) && e@ == "exists"@);
    assert(denied matches Err(e) && e@ == "denied"@);
    let blocked = finish_publication(false, refused, skip);
    let adopted = finish_publication(true, skip, ok);
    let cleanup = finish_publication(false, ok, refused);
    assert(blocked.is_err() && adopted.is_ok() && cleanup.is_err());
}

fn logging_only_falls_back_for_absent_policy() {
    use super::policy::cli::{host_root_argument, route_cli};
    let flag = |arg: &u8| -> (ok: bool) ensures ok == (*arg == 7), { *arg == 7 };
    let args = [7u8, 1, 7, 2];
    let root = host_root_argument(&args, flag);
    assert(args@[0] == 7);
    assert(!flag.ensures((&args@[0],), false));
    assert(root matches Some(p) && *p == 1);
    let dangling = [7u8];
    if host_root_argument(&dangling, flag).is_some() { panic!(); }
    let direct = || -> (code: u8) ensures code == 2, { 2 };
    let logged = || -> (r: Result<u8, String>) ensures r == Ok::<u8, String>(0), { Ok(0) };
    let missing = route_cli(Err((true, "absent".to_string())), direct, logged);
    let denied = route_cli(Err((false, "denied".to_string())), direct, logged);
    let present = route_cli(Ok(()), direct, logged);
    assert(missing == Ok::<u8, String>(2) && present == Ok::<u8, String>(0));
    assert(denied matches Err(e) && e@ == "denied"@);
}

fn child_failure_precedes_a_broken_pipe_and_preserves_diagnostics() {
    use super::policy::{command_error, command_status};
    let failed = || -> (e: String) ensures e@ == "exit"@, { "exit".to_string() };
    let pipe = command_status(true, Err("pipe".to_string()), failed);
    let both = command_status(false, Err("pipe".to_string()), failed);
    let success = command_status(true, Ok(()), failed);
    assert(pipe matches Err(e) && e@ == "pipe"@);
    assert(both matches Err(e) && e@ == "exit"@);
    assert(success.is_ok());
    let empty = command_error(Ok(("", "")), failed);
    let newline = command_error(Ok(("\n", "")), failed);
    let message = command_error(Ok(("denied\n", "denied")), failed);
    let decode = command_error(Err("decode".to_string()), failed);
    proof {
        reveal_strlit("");
        reveal_strlit("\n");
        reveal_strlit("denied\n");
    }
    assert(empty@ == "exit"@ && newline@ == ""@ && message@ == "denied"@ && decode@ == "decode"@);
}

fn alias_chain_and_platform_boundaries() {
    use super::policy::{alias_platform, alias_shape, valid_chain};
    let valid = |_: &u8| -> (ok: bool) ensures ok, { true };
    let check = |n: &u8| -> (ok: bool) ensures ok == (*n != 0), { *n != 0 };
    let empty: [u8; 0] = [];
    let max = [1u8; 40];
    let long = [1u8; 41];
    let broken = [1u8, 0, 2];
    if valid_chain(&empty, false, valid) || !valid_chain(&max, true, valid)
        || valid_chain(&long, true, valid) || !valid_chain(&long, false, valid) { panic!(); }
    let accepted = valid_chain(&broken, false, check);
    assert(broken@[1] == 0);
    assert(!check.ensures((&broken@[1],), true));
    assert(!accepted);
    let linux = "linux-x86_64";
    let mac = "macos-aarch64";
    let intel = "macos-x86_64";
    if !alias_platform(Some(linux), linux, true) || alias_platform(Some(linux), linux, false)
        || !alias_platform(Some(mac), mac, false) || !alias_platform(Some(intel), intel, false)
        || alias_platform(Some(mac), mac, true) || alias_platform(Some(mac), intel, false)
        || alias_platform(None, linux, true) { panic!(); }
    if !alias_shape(true, true, None, true) || !alias_shape(true, true, Some((true, true)), true)
        || alias_shape(true, true, Some((false, true)), true)
        || alias_shape(true, true, Some((true, false)), true)
        || alias_shape(true, false, None, true) || alias_shape(false, true, None, true)
        || alias_shape(true, true, None, false) { panic!(); }
}

fn sdk_hops_consume_declared_links_without_skipping_components() {
    use super::policy::{sdk_advance, sdk_component, sdk_descendant, sdk_hop, sdk_hops, sdk_target};
    if !sdk_descendant(true, true, false) || sdk_descendant(true, true, true)
        || sdk_descendant(false, true, false) || sdk_descendant(true, false, false)
        || sdk_hops(usize::MAX, 1).is_ok() { panic!(); }
    let count = sdk_hops(4, 2);
    assert(count == Ok::<usize, &str>(6));
    let redirect = sdk_hop(false, true, true, true, false, false);
    let regular = sdk_hop(true, false, false, false, true, false);
    assert(redirect == Ok::<bool, &str>(true) && regular == Ok::<bool, &str>(false));
    if sdk_hop(false, true, true, false, false, false).is_ok()
        || sdk_hop(true, true, false, false, false, false).is_ok()
        || sdk_hop(true, false, true, false, true, false).is_ok()
        || sdk_hop(false, false, false, false, true, false).is_ok() { panic!(); }
    let mismatch = || -> (e: String) ensures e@ == "wrong"@, { "wrong".to_string() };
    let changed = sdk_target(true, false, true, mismatch);
    let bad_dir = sdk_target(false, true, false, mismatch);
    let leaf = sdk_target(true, true, false, mismatch);
    assert(changed matches Err(e) && e@ == "wrong"@);
    assert(bad_dir.is_err() && leaf == Ok::<bool, String>(false));
    let move_to = |_: u8| -> (r: Result<u8, String>) ensures r == Ok::<u8, String>(2), { Ok(2) };
    let moved = sdk_advance(1u8, true, move_to);
    let stayed = sdk_advance(1u8, false, move_to);
    let same = sdk_component(1u8, false, move_to);
    assert(moved == Ok::<(u8, bool), String>((2, false)));
    assert(stayed == Ok::<(u8, bool), String>((1, true)) && same == Ok::<u8, String>(1));
}

fn native_attribute_reads_preserve_errors_and_skip_zero_size() {
    use super::policy::{attribute_count, clear_attributes};
    let failure = || -> (e: u8) ensures e == 3, { 3 };
    let failed = attribute_count(-1, failure);
    let empty = attribute_count(0, failure);
    let present = attribute_count(4, failure);
    assert(failed == Err::<usize, u8>(3) && empty == Ok::<usize, u8>(0)
        && present == Ok::<usize, u8>(4));
    let skipped = clear_attributes(0, |_: usize| -> (r: Result<(), u8>) requires false, { Ok(()) });
    let blocked = clear_attributes(4, |n: usize| -> (r: Result<(), u8>)
        requires n == 4, ensures r == Err::<(), u8>(9), { Err(9) });
    assert(skipped.is_ok() && blocked == Err::<(), u8>(9));
}

fn metadata_failure_cannot_be_reported_as_absence() {
    use super::policy::{FileObservation, inspect_prefix, read_observed};
    let symlink = || -> (e: String) ensures e@ == "linked"@, { "linked".to_string() };
    let denied = |_: u8| -> (e: String) ensures e@ == "denied"@, { "denied".to_string() };
    let fatal = inspect_prefix(Err((false, 3u8)), symlink, denied);
    let absent = inspect_prefix(Err((true, 3u8)), symlink, denied);
    let linked = inspect_prefix(Ok(true), symlink, denied);
    assert(fatal matches Err(e) && e@ == "denied"@);
    assert(absent.is_ok());
    assert(linked matches Err(e) && e@ == "linked"@);
    let no_read = || -> (r: Result<u8, String>) requires false, { Ok(0) };
    let missing = read_observed(FileObservation::Absent, no_read, symlink, denied);
    let failed = read_observed(FileObservation::Failed(3u8), no_read, symlink, denied);
    assert(missing == Ok::<Option<u8>, String>(None));
    assert(failed matches Err(e) && e@ == "denied"@);
}

fn native_clone_and_reservation_outcomes() {
    use super::policy::{clone_fallback, clone_result, clone_status, reserve_if_needed};
    let success = clone_status(0, || -> (e: u8) requires false, { 0u8 });
    let denied = clone_status(-1, || -> (e: u8) ensures e == 13u8, { 13u8 });
    let full = clone_status(1, || -> (e: u8) ensures e == 28u8, { 28u8 });
    assert(success == Ok::<(), u8>(()));
    assert(denied == Err::<(), u8>(13u8));
    assert(full == Err::<(), u8>(28u8));
    let unavailable = [3i32, 5];
    if !clone_fallback(Some(3), &unavailable, false, 7)
        || !clone_fallback(Some(7), &unavailable, true, 7)
        || clone_fallback(Some(7), &unavailable, false, 7)
        || clone_fallback(None, &unavailable, true, 7)
        || clone_fallback(Some(8), &unavailable, true, 7) { panic!(); }
    let fallback = clone_result(1u8, Err::<u8, (bool, u8)>((true, 9)));
    let failed = clone_result(1u8, Err::<u8, (bool, u8)>((false, 9)));
    let cloned = clone_result(1u8, Ok::<u8, (bool, u8)>(2));
    assert(fallback == Ok::<Option<(u8, u8)>, u8>(None));
    assert(failed == Err::<Option<(u8, u8)>, u8>(9));
    assert(cloned == Ok::<Option<(u8, u8)>, u8>(Some((1u8, 2u8))));
    let never = |_: i64| -> (out: Result<(), String>) requires false, { Ok(()) };
    let zero = reserve_if_needed(0, never);
    let excessive = reserve_if_needed(u64::MAX, never);
    let failed = reserve_if_needed(8, |size: i64| -> (out: Result<(), String>)
        requires size == 8, ensures out.is_err(), { Err("allocation".to_string()) });
    assert(zero.is_ok() && excessive.is_err() && failed.is_err());
}

fn reclaim_requires_an_expired_lock_and_reports_real_errors() {
    use super::policy::{reclaim_stage, reclaim_warning};
    let name = [65u8; 16];
    assert forall|i: int| 0 <= i < 16 implies #[trigger] name@[i] == 65 by {}
    let busy = || -> (r: Result<Option<(u8, Option<u64>)>, u8>)
        ensures r == Ok::<Option<(u8, Option<u64>)>, u8>(None), { Ok(None) };
    let expired = || -> (r: Result<Option<(u8, Option<u64>)>, u8>)
        ensures r == Ok::<Option<(u8, Option<u64>)>, u8>(Some((5u8, Some(86400u64)))),
        { Ok(Some((5, Some(86400)))) };
    let fail = |lease: u8| -> (r: Result<(), u8>) ensures r == Err::<(), u8>(lease), { Err(lease) };
    let ignored = reclaim_stage(None, expired, fail);
    let occupied = reclaim_stage(Some(&name), busy, fail);
    let attempted = reclaim_stage(Some(&name), expired, fail);
    assert(ignored.is_ok() && occupied.is_ok() && attempted == Err::<(), u8>(5));
    let missing = reclaim_warning(Err((true, 2u8)), |_: u8| requires false, {});
    let denied = reclaim_warning(Err((false, 3u8)), |code: u8| requires code == 3, {});
    assert(!missing && denied);
}

fn replacement_directory_stops_before_the_marker() {
    use super::policy::inspect_stage;
    let no_path = || -> (r: Result<bool, u8>) requires false, { Ok(true) };
    let no_marker = || -> (r: Result<Option<(bool, u64, u64)>, u8>) requires false, { Ok(None) };
    let replaced = inspect_stage(false, no_path, no_marker);
    assert(replaced == Ok::<bool, u8>(false));
    let fail = || -> (r: Result<bool, u8>) ensures r == Err::<bool, u8>(4), { Err(4) };
    let missing = inspect_stage(true, fail, no_marker);
    assert(missing == Err::<bool, u8>(4));
}

fn retention_session_requires_evidence_and_reuses_its_handle() {
    use super::policy::{ensure_open, release_workspace, require_owner, retention_enabled};
    let absent = retention_enabled(Err((true, 3u8)));
    let denied = retention_enabled(Err((false, 3u8)));
    let present = retention_enabled::<u8>(Ok(()));
    assert(absent == Ok::<bool, u8>(false) && present == Ok::<bool, u8>(true));
    assert(denied == Err::<bool, u8>(3));
    let mut slot: Option<u8> = None;
    let failed = ensure_open(&mut slot, || -> (r: Result<u8, String>) ensures r.is_err(),
        { Err("open".to_string()) });
    assert(failed.is_err() && slot.is_none());
    let created = ensure_open(&mut slot, || -> (r: Result<u8, String>) ensures r == Ok::<u8, String>(7),
        { Ok(7) });
    assert(created.is_ok() && slot == Some(7u8));
    let reused = ensure_open(&mut slot, || -> (r: Result<u8, String>) requires false, { Ok(8) });
    assert(reused.is_ok() && slot == Some(7u8));
    let removed = release_workspace(slot, |id: u8| -> (r: Result<(), String>)
        requires id == 7, ensures r.is_err(), { Err("remove".to_string()) });
    let empty = release_workspace(None, |_: u8| -> (r: Result<(), String>) requires false, { Ok(()) });
    assert(removed.is_err() && empty.is_ok());
    if require_owner(true).is_err() || require_owner(false).is_ok() { panic!(); }
}

fn transfer_requires_local_ownership_and_sealing(copy_error: String, seal_error: String) {
    use super::policy::{admit_transfer, seal_transfer};
    if admit_transfer(false, true).is_err() || admit_transfer(true, true).is_ok()
        || admit_transfer(false, false).is_ok() || admit_transfer(true, false).is_ok() { panic!(); }
    let fail = || -> (r: Result<(), String>) ensures r == Err::<(), String>(seal_error),
        { Err(seal_error) };
    let closed = seal_transfer(Ok(5u64), fail);
    assert(closed == Err::<u64, String>(seal_error));
    let failed = seal_transfer(Err::<u64, String>(copy_error),
        || -> (r: Result<(), String>) ensures r matches Err(e) && e@ == "seal"@, { Err("seal".to_string()) });
    assert(failed == Err::<u64, String>(copy_error));
}

fn sync_requires_complete_write(digest: String, error: String) {
    use super::policy::finish_stage;
    let no_sync = || -> (r: Result<(), String>) requires false, { Ok(()) };
    let mismatch = || -> (r: String) ensures r@ == "mismatch"@, { "mismatch".to_string() };
    let failed = finish_stage(5, 2, Err(error), no_sync, mismatch);
    assert(failed == Err::<(String, u64), String>(error));
    let incomplete = finish_stage(5, 2, Ok(("a".to_string(), 5)), no_sync, mismatch);
    assert(incomplete matches Err(e) && e@ == "mismatch"@);
    let sync = || -> (r: Result<(), String>) ensures r matches Err(e) && e@ == "sync"@,
        { Err("sync".to_string()) };
    let unsynced = finish_stage(5, 0, Ok((digest, 5)), sync, mismatch);
    assert(unsynced matches Err(e) && e@ == "sync"@);
}

fn partial_write_keeps_unspent_bytes() {
    use super::policy::{stage_complete, write_with_limit};
    let mut left = 8u64;
    let overflow = || -> (code: u8) ensures code == 1, { 1 };
    let partial = || -> (r: Result<usize, u8>) ensures r == Ok::<usize, u8>(3), { Ok(3) };
    let ok = write_with_limit(&mut left, 8, partial, overflow);
    assert(ok == Ok::<usize, u8>(3) && left == 5);
    let forbidden = || -> (r: Result<usize, u8>) requires false, { Ok(6) };
    let too_many = write_with_limit(&mut left, 6, forbidden, overflow);
    assert(too_many == Err::<usize, u8>(1) && left == 5);
    let failed = || -> (r: Result<usize, u8>) ensures r == Err::<usize, u8>(2), { Err(2) };
    let error = write_with_limit(&mut left, 5, failed, overflow);
    assert(error == Err::<usize, u8>(2) && left == 5);
    let too_large = write_with_limit(&mut left, 2, partial, overflow);
    assert(too_large == Err::<usize, u8>(1) && left == 5);
    if stage_complete(8, 8, left) || stage_complete(8, 7, 0)
        || !stage_complete(8, 8, 0) || !stage_complete(0, 0, 0) { panic!(); }
}

fn local_store_skips_the_producer_and_adoption_propagates_its_reply(error: String) {
    use super::policy::retention_request;
    let forbidden = || -> (r: Result<bool, String>) requires false, { Ok(true) };
    let local = retention_request(false, false, forbidden);
    assert(local == Ok::<bool, String>(false));
    let accept = || -> (r: Result<bool, String>) ensures r == Ok::<bool, String>(true), { Ok(true) };
    let accepted = retention_request(true, false, accept);
    assert(accepted == Ok::<bool, String>(true));
    let fail = || -> (r: Result<(), String>) ensures r == Err::<(), String>(error), { Err(error) };
    let rejected = retention_request(true, (), fail);
    assert(rejected == Err::<(), String>(error));
}

fn staging_recovery_rejects_unproven_identity(dev: u64, inode: u64, changed: u64)
    requires inode != changed,
{
    use super::policy::{owned_marker, same_stage, stage_expired, stage_suffix};
    let held = (dev, inode);
    if !same_stage(held, held, true, true)
        || same_stage(held, (dev, changed), true, true)
        || same_stage(held, held, false, true)
        || same_stage(held, held, true, false)
        || owned_marker(None)
        || owned_marker(Some((false, 1, 0)))
        || owned_marker(Some((true, 2, 0)))
        || owned_marker(Some((true, 1, 1)))
        || !owned_marker(Some((true, 1, 0)))
        || stage_expired(None) || stage_expired(Some(86399)) || !stage_expired(Some(86400))
        || stage_suffix(&[48u8; 15]) { panic!(); }
    let invalid = [47u8; 16];
    let rejected = stage_suffix(&invalid);
    assert(invalid@[0] == 47);
    assert(!rejected);
    let valid = [90u8; 16];
    let accepted = stage_suffix(&valid);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] valid@[i] == 90 by { }
    assert(accepted);
}

fn reservation_boundaries() {
    use super::policy::reservation_size;
    if !matches!(reservation_size(0), Ok(None))
        || !matches!(reservation_size(1), Ok(Some(1)))
        || !matches!(reservation_size(9223372036854775807), Ok(Some(i64::MAX)))
        || !matches!(reservation_size(9223372036854775808), Err(_))
        || !matches!(reservation_size(u64::MAX), Err(_)) { panic!(); }
}
}
