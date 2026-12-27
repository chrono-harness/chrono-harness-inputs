#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::composition::CompositionEndpoint;
#[cfg(not(verus_keep_ghost))]
use crate::command::CommandSpec;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, de::DeserializeOwned};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;
use std::collections::BTreeSet;

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, serde::Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Finding {
    code: String,
    level: String,
    message: String,
    delta_refs: Vec<String>,
    causes: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct FilemapSelection {
    tests: Vec<String>,
    retired_tests: Vec<String>,
    findings: Vec<Finding>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CapturePlan {
    pub schema: String,
    pub effective_config: String,
    pub selection: Option<Value>,
    pub required: BTreeSet<String>,
    #[serde(default)]
    pub installed_paths: BTreeMap<String, std::path::PathBuf>,
    #[serde(default)]
    pub sdk_aliases: BTreeMap<String, SdkAliasObservation>,
    #[serde(default)]
    pub system_aliases: BTreeMap<String, SystemAliasObservation>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct SystemAliasObservation {
    pub alias: crate::files::SystemAlias,
    pub sha256: String,
    pub length: u64,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SdkAliasObservation {
    #[serde(skip)]
    pub location: String,
    pub alias: crate::files::SdkAlias,
    pub sha256: String,
    pub length: u64,
}

verus! {
impl Finding {
    pub closed spec fn level_view(&self) -> Seq<char> { self.level@ }
}

pub fn contains_error(findings: &[Finding]) -> (error: bool)
    ensures error == (exists|i: int| 0 <= i < findings.len()
        && #[trigger] findings[i].level_view() == "error"@),
{
    let mut i = 0;
    while i < findings.len()
        invariant i <= findings.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] findings[j].level_view() != "error"@,
        decreases findings.len() - i,
    {
        proof { assert(findings[i as int].level_view() == findings[i as int].level@); }
        if findings[i].level.as_str() == "error" {
            return true;
        }
        i += 1;
    }
    false
}

pub fn query_succeeded(code: i32) -> (ok: bool)
    ensures ok == (code == 0),
{ code == 0 }

/// The transport has decoded stderr and removed a single trailing newline.
pub fn has_diagnostic(message: &str) -> (present: bool)
    ensures present == (message@.len() > 0),
{ !message.is_empty() }

pub(crate) fn response<T, D, F>(code: i32, decode: D, failure: F) -> (out: Result<T, String>)
    where D: FnOnce() -> Result<T, String>, F: FnOnce() -> String
    requires code == 0 ==> decode.requires(()), code != 0 ==> failure.requires(()),
    ensures if code == 0 { decode.ensures((), out) }
        else { out matches Err(e) && failure.ensures((), e) },
{
    if query_succeeded(code) { decode() } else { Err(failure()) }
}

pub(crate) fn route_scope<'a>(scope: DeltaScope<'a>, selected: bool)
    -> (out: Result<Option<&'a str>, String>)
    ensures match scope {
        DeltaScope::Unit(unit) => out == Ok::<Option<&str>, String>(Some(unit)),
        DeltaScope::Detector if selected => out matches Err(e) && e@ == "E_INPUT_SCOPE: selected tests require unit originals"@,
        _ => out == Ok::<Option<&str>, String>(None),
    },
{
    match scope {
        DeltaScope::Detector if selected => Err("E_INPUT_SCOPE: selected tests require unit originals".to_string()),
        DeltaScope::Unit(unit) => Ok(Some(unit)),
        _ => Ok(None),
    }
}

pub(crate) fn inherited_variable<R: FnOnce() -> Result<Option<String>, String>>(
    credential: bool, read: R,
) -> (out: Result<Option<String>, String>)
    requires !credential ==> read.requires(()),
    ensures if credential { out == Ok::<Option<String>, String>(None) } else { read.ensures((), out) },
{
    if credential { Ok(None) } else { read() }
}

pub(crate) fn projected_row(same_path: bool, reserved: bool) -> (take: bool)
    ensures take == (same_path && reserved),
{
    same_path && reserved
}

pub(crate) fn admit_findings<F: FnOnce() -> Result<String, String>>(findings: &[Finding], diagnostic: F)
    -> (out: Result<(), String>)
    requires diagnostic.requires(()),
    ensures out.is_err() == (exists|i: int| 0 <= i < findings.len()
        && #[trigger] findings[i].level_view() == "error"@),
        out matches Err(e) ==> diagnostic.ensures((), Ok::<String, String>(e))
            || diagnostic.ensures((), Err::<String, String>(e)),
{
    if contains_error(findings) { Err(diagnostic()?) } else { Ok(()) }
}

/// Query HEAD only for the expected checkout, preserving a failed observation.
pub(crate) fn checked_checkout<H: FnOnce() -> Result<bool,String>>(
    root: Result<bool,String>, head: H,
) -> (out: Result<(),String>)
    requires root == Ok::<bool,String>(true) ==> head.requires(()),
    ensures match root {
        Err(e) => out == Err(e),
        Ok(false) => out matches Err(e) && e@ == "E_INPUT_SCOPE: base checkout root differs"@,
        Ok(true) => match out {
            Ok(()) => head.ensures((), Ok(true)),
            Err(e) => head.ensures((), Err(e)) || (head.ensures((), Ok(false))
                && e@ == "E_INPUT_SCOPE: base checkout HEAD differs"@),
        },
    },
{
    if !root? { return Err("E_INPUT_SCOPE: base checkout root differs".to_string()); }
    if !head()? { return Err("E_INPUT_SCOPE: base checkout HEAD differs".to_string()); }
    Ok(())
}

pub(crate) fn base_configuration(entry: bool, effective: bool) -> (out: Result<(),String>)
    ensures out.is_ok() == (entry && effective),
        out matches Err(e) ==> e@ == "E_INPUT_SCOPE: missing base configuration"@,
{
    if entry && effective { Ok(()) }
    else { Err("E_INPUT_SCOPE: missing base configuration".to_string()) }
}

pub(crate) fn original_bytes(expected: Option<&[u8]>, actual: &[u8]) -> (same: bool)
    ensures same == (expected matches Some(bytes) && bytes@ == actual@),
{
    let Some(bytes) = expected else { return false; };
    if bytes.len() != actual.len() { return false; }
    let mut i = 0;
    while i < actual.len()
        invariant expected == Some(bytes), bytes.len() == actual.len(), i <= actual.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] bytes[j] == actual[j],
        decreases actual.len() - i,
    {
        if bytes[i] != actual[i] {
            assert(bytes@[i as int] != actual@[i as int]);
            return false;
        }
        i += 1;
    }
    assert(bytes@ =~= actual@);
    true
}

pub fn session_result<T>(read: Result<T, String>, wait: Result<Option<String>, String>)
    -> (out: Result<T, String>)
    ensures match wait {
        Err(e) => out == Err(e),
        Ok(status) => match read {
            Err(e) => out == Err(e),
            Ok(value) => match status {
                Some(e) => out == Err(e),
                None => out == Ok(value),
            },
        },
    },
{
    let status = wait?;
    let value = read?;
    match status { Some(e) => Err(e), None => Ok(value) }
}

#[derive(Clone, Copy)]
pub enum EndpointView {
    Registry(CompositionEndpoint),
    CheckedOut(CompositionEndpoint),
}

impl EndpointView {
    pub fn request(self) -> (out: (&'static str, CompositionEndpoint))
        ensures match self {
            Self::Registry(endpoint) => out.0@ == "registry-snapshot"@ && out.1 == endpoint,
            Self::CheckedOut(endpoint) => out.0@ == "checked-out-snapshot"@ && out.1 == endpoint,
        },
    {
        match self {
            Self::Registry(endpoint) => (endpoint_operation(false), endpoint),
            Self::CheckedOut(endpoint) => (endpoint_operation(true), endpoint),
        }
    }
}

pub fn check_originals<C, F: FnOnce(C) -> Result<(), String>>(
    baseline: Option<C>, endpoint: CompositionEndpoint, verify: F,
) -> (out: Result<(), String>)
    requires forall|root: C| baseline == Some(root) && endpoint is Base ==> verify.requires((root,)),
    ensures match (baseline, endpoint) {
        (Some(root), CompositionEndpoint::Base) => verify.ensures((root,), out),
        _ => out.is_ok(),
    },
{
    match (baseline, endpoint) {
        (Some(root), CompositionEndpoint::Base) => verify(root),
        _ => Ok(()),
    }
}

pub fn retain_output_modes(endpoint: CompositionEndpoint) -> (yes: bool)
    ensures yes == (endpoint is Candidate),
{
    matches!(endpoint, CompositionEndpoint::Candidate)
}

pub(crate) fn endpoint_operation(checked_out: bool) -> (op: &'static str)
    ensures op@ == if checked_out { "checked-out-snapshot"@ } else { "registry-snapshot"@ },
{
    if checked_out { "checked-out-snapshot" } else { "registry-snapshot" }
}
}

#[derive(Clone, Copy)]
pub enum CaptureScope<'a> {
    All,
    Unit(&'a str),
    Required(&'a BTreeSet<String>),
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d5e7967d8428c9f8b0f6be5febf10f494fd52803f09be99ff83034c70f26da7b Borrow UTF-8 bytes for the verified installed member policy.
fn normal_member(path: &str) -> bool {
    crate::files::path_allowed(path.as_bytes(), crate::files::PathKind::Member)
}

/// Ask registration to interpret the same fixed documents held by capture.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5cf12fb65241c7e64adb9e9b57545f5967af19902bcfd034a144c57ca024491e Forward the registration callback without a release-toolchain override.
pub fn capture_plan(
    config: &str,
    endpoint: &Endpoint,
    scope: CaptureScope<'_>,
    search_path: &str,
    inherited: &serde_json::Map<String, Value>,
    invoke: impl FnOnce(&CommandSpec, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>), String>,
) -> Result<CapturePlan, String> {
    capture_plan_from(
        config,
        endpoint,
        scope,
        search_path,
        inherited,
        None,
        None,
        invoke,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 827fbfa5145223edf7c4c2deb31ca50238710325acd26fbd9fc4ef4295a98099 Exchange registration JSON using the verified operation, scope, endpoint and mapping checks.
pub fn capture_plan_from(
    config: &str,
    endpoint: &Endpoint,
    scope: CaptureScope<'_>,
    search_path: &str,
    inherited: &serde_json::Map<String, Value>,
    release: Option<&std::path::Path>,
    baseline: Option<(&str, &str, &str)>,
    invoke: impl FnOnce(&CommandSpec, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>), String>,
) -> Result<CapturePlan, String> {
    let documents = &endpoint.values;
    let selected = endpoint.effective_config()?;
    let mut request = serde_json::json!({"config": config, "documents": documents, "unit": null});
    if let Some((base, candidate, commit)) = baseline {
        request["baseline"] = serde_json::json!(true);
        request["endpoint"] =
            serde_json::json!({"base":base,"candidate":candidate,"commit":commit});
    }
    match scope {
        CaptureScope::All => {}
        CaptureScope::Unit(unit) => request["unit"] = serde_json::json!(unit),
        CaptureScope::Required(ids) => {
            // Registration scopes its installed path lookups before any live file reads.
            let _ = super::retained_shape::validate_entries(ids.iter(), ids.len(), |mut rows| {
                let id = rows.next().ok_or("missing projected input")?;
                super::files::admit_component(
                    selected["environment"]["inputs"]
                        .as_array()
                        .is_some_and(|rows| {
                            rows.iter().any(|input| input["id"].as_str() == Some(id))
                        }),
                    || format!("E_INPUT_SCOPE: unregistered projected input {id}"),
                )?;
                Ok::<_, String>(rows)
            })?;
            request["required"] = serde_json::json!(ids);
        }
    }
    let environment = &selected["environment"];
    let inputs = environment["inputs"].as_array();
    let env = BTreeMap::from([("PATH".into(), search_path.into())]);
    if inputs.into_iter().flatten().any(|row| {
        crate::capture_mapping::inherit_tools(
            row.get("sdk_alias").is_some(),
            row.get("relative_to_sysroot").is_some(),
            row.get("xcrun_tool").is_some(),
        )
    }) {
        request["inherited_environment"] = serde_json::json!(inherited);
    }
    let operation = crate::capture_mapping::capture_operation(release.is_some());
    if let Some(directory) = release {
        request = serde_json::json!({"capture":request, "release_toolchains":directory});
    }
    let reply: CapturePlan = query(
        "chrono-judge-registration",
        operation,
        &request,
        &selected["protocol"],
        &env,
        invoke,
    )?;
    let projection = match scope {
        CaptureScope::Required(ids) => Some((
            &reply.required == ids,
            selected["schema_version"]
                .as_u64()
                .ok_or("invalid configuration version")
                .map(|version| {
                    reply.schema
                        == crate::snapshot::snapshot_schema_for(
                            version,
                            endpoint.selection.is_some(),
                        )
                }),
        )),
        _ => None,
    };
    let scope = crate::capture_mapping::check_scope(
        reply.effective_config == endpoint.effective_path,
        reply.selection == endpoint.selection,
        projection,
    );
    crate::capture_mapping::checked_mappings(
        scope,
        reply,
        |plan| installed_mappings(selected, plan),
        |mut plan| {
            sdk_mappings(selected, &mut plan)?;
            Ok(plan)
        },
        |plan| system_mappings(selected, plan),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1ccccef3dffaead917905f20adf91e5c6c7bae7e22735b24760d41d642a0d99c Supply native path suffixes, OS identity and serde tool fields to verified mapping rules in registration order.
fn installed_mappings(selected: &Value, reply: &CapturePlan) -> Result<(), String> {
    let version = selected["schema_version"].as_u64();
    let current = version == Some(5);
    let inputs = selected["environment"]["inputs"].as_array();
    let tools = selected["tools"].as_array();
    let rows = inputs.map(Vec::as_slice).unwrap_or_default();
    let _ = super::retained_shape::validate_entries(rows.iter(), rows.len(), |mut rows| {
        let input = rows.next().ok_or("missing input")?;
        if !crate::capture_mapping::declared_identity(
            version,
            input.get("sha256").is_some(),
            input.get("length").is_some(),
        ) {
            return Err(format!(
                "E_INPUT_PATH: unexpected input identity for {}",
                input["id"]
            ));
        }
        if let Some(id) = input["id"].as_str() {
            if let Some(origin) = crate::capture_mapping::missing_member(
                reply.required.contains(id),
                reply.installed_paths.contains_key(id),
                input.get("xcrun_tool").is_some(),
                input.get("relative_to_sysroot").is_some(),
                input.get("relative_to_tool").is_some(),
            ) {
                return Err(format!(
                    "E_INPUT_PATH: missing {origin} member mapping for {id}"
                ));
            }
        }
        Ok::<_, String>(rows)
    })?;
    let rejected =
        crate::capture_mapping::first_invalid(reply.installed_paths.iter(), |id, target| {
            let input =
                inputs.and_then(|rows| rows.iter().find(|row| row["id"].as_str() == Some(id)));
            let location = input.and_then(|row| row["location"].as_str());
            if let Some(input) = input.filter(|row| row.get("xcrun_tool").is_some()) {
                let platform = format!("macos-{}", std::env::consts::ARCH);
                return crate::capture_mapping::xcode_mapping(
                    cfg!(target_os = "macos")
                        && reply
                            .selection
                            .as_ref()
                            .is_some_and(|s| s["platform"] == platform),
                    matches!(version, Some(4 | 5)) && reply.schema == crate::SNAPSHOT_SCHEMA_V3,
                    reply.required.contains(id),
                    input["xcrun_tool"] == true,
                    [
                        "relative_to_sysroot",
                        "relative_to_tool",
                        "sdk_alias",
                        "system_alias",
                    ]
                    .iter()
                    .any(|key| input.get(*key).is_some()),
                    input["presence"] == "present",
                    current
                        || input["sha256"]
                            .as_str()
                            .is_some_and(crate::files::is_digest),
                    target
                        .to_str()
                        .and_then(|path| path.strip_prefix('/'))
                        .is_some_and(normal_member),
                    location,
                    location.is_some_and(|name| target.ends_with(name)),
                );
            }
            if let Some(input) = input.filter(|row| row.get("relative_to_sysroot").is_some()) {
                let selector = &input["relative_to_sysroot"];
                let identifier = |name: &str| {
                    selector[name]
                        .as_str()
                        .is_some_and(|value| crate::capture_mapping::identifier(value.as_bytes()))
                };
                let tool = selector["tool"].as_str().is_some_and(|id| {
                    tools.into_iter().flatten().any(|tool| {
                        tool["id"] == id
                            && matches!(
                                tool["program"].as_str(),
                                Some(".chrono-harness/bin/verus" | ".chrono-harness/bin/rustc")
                            )
                    })
                });
                return crate::capture_mapping::sysroot_mapping(
                    version,
                    reply.required.contains(id),
                    input["presence"] == "present",
                    input.get("relative_to_tool").is_some() || input.get("sdk_alias").is_some(),
                    selector.as_object().map(|fields| fields.len()),
                    if current {
                        selector.get("toolchain").is_some()
                    } else {
                        identifier("toolchain")
                    },
                    identifier("target"),
                    tool,
                    input["length"].as_u64().is_some(),
                    input["sha256"]
                        .as_str()
                        .is_some_and(crate::files::is_digest),
                    target
                        .to_str()
                        .and_then(|path| path.strip_prefix('/'))
                        .is_some_and(normal_member),
                    location.is_some_and(|path| normal_member(path) && target.ends_with(path)),
                );
            }
            let anchor = input.and_then(|row| row.get("relative_to_tool"));
            let declared = tools.and_then(|rows| {
                rows.iter().find(|tool| match anchor {
                    Some(anchor) => anchor.is_string() && tool["id"] == *anchor,
                    None => tool["program"]
                        .as_str()
                        .is_some_and(|program| Some(program) == location),
                })
            });
            let member = declared
                .and_then(|tool| tool["program"].as_str())
                .and_then(|path| path.strip_prefix(".chrono-harness/bin/"))
                .map(str::as_bytes);
            let program = crate::capture_mapping::anchored_program(
                declared.is_some(),
                anchor.is_some(),
                matches!(version, Some(4 | 5)),
                location.is_some_and(|path| normal_member(path) && target.ends_with(path)),
            );
            crate::capture_mapping::permitted(
                reply.required.contains(id),
                target.is_absolute(),
                input.is_some_and(|row| row["presence"] == "present"),
                member,
                current
                    || input
                        .and_then(|row| row["sha256"].as_str())
                        .is_some_and(crate::files::is_digest),
                program,
            )
        });
    if let Some(id) = rejected {
        return Err(format!(
            "E_INPUT_PATH: invalid installed tool mapping for {id}"
        ));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5c338e9962f2d69143ec2f46f4b1647ce6c43ce140723e7f75a95fc1b9f8a3d6 Decode SDK declarations and consume observed aliases during the verified first-error traversal.
fn sdk_mappings(selected: &Value, reply: &mut CapturePlan) -> Result<(), String> {
    let inputs = selected["environment"]["inputs"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default();
    let sdk_aliases: BTreeMap<_, _> = reply
        .sdk_aliases
        .iter_mut()
        .map(|(id, observation)| (id.as_str(), observation))
        .collect();
    let (_, sdk_aliases) = super::retained_shape::validate_entries(
        (inputs.iter(), sdk_aliases),
        inputs.len(),
        |(mut rows, mut sdk_aliases)| {
            let input = rows.next().ok_or("missing SDK input")?;
            let id = input["id"].as_str();
            let Some((id, declaration)) = crate::capture_mapping::required_alias(
                id,
                input.get("sdk_alias"),
                id.is_some_and(|id| reply.required.contains(id)),
            ) else {
                return Ok((rows, sdk_aliases));
            };
            let location = input["location"].as_str().unwrap_or("<invalid location>");
            let fail = |message: &str| format!("E_INPUT_PATH: {location}: {message} ({id})");
            let observation = sdk_aliases
                .remove(id)
                .ok_or_else(|| fail("missing registrar SDK alias observation"))?;
            let alias: crate::files::SdkAlias = serde_json::from_value(declaration.clone())
                .map_err(|e| fail(&format!("invalid SDK alias declaration: {e}")))?;
            let selected_platform = reply
                .selection
                .as_ref()
                .and_then(|selection| selection["platform"].as_str());
            observation.alias.validate(selected_platform)?;
            super::files::admit_component(selected_platform == Some(&alias.platform), || {
                fail("SDK platform mismatch")
            })?;
            let native = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
            observation.alias.validate(Some(&native))?;
            let bound = observation.alias.bind_declaration(
                &alias,
                location,
                selected["schema_version"] == 5,
            );
            super::files::admit_component(
                crate::capture_mapping::alias_mapping(
                    matches!(selected["schema_version"].as_u64(), Some(4 | 5))
                        && reply.schema == crate::SNAPSHOT_SCHEMA_V3,
                    input["presence"] == "present",
                    input.get("relative_to_tool").is_some()
                        || input.get("relative_to_sysroot").is_some(),
                    reply.installed_paths.contains_key(id),
                    crate::files::is_digest(&observation.sha256),
                    selected["schema_version"] == 5
                        || input["sha256"].as_str() == Some(&observation.sha256),
                    bound.is_some(),
                    None,
                ),
                || fail("registrar SDK alias observation differs from the fixed declaration"),
            )?;
            observation.location = bound.ok_or_else(|| fail("missing bound SDK location"))?;
            Ok::<_, String>((rows, sdk_aliases))
        },
    )?;
    if let Some((id, observation)) = sdk_aliases.first_key_value() {
        return Err(format!(
            "E_INPUT_PATH: {}: unexpected registrar SDK alias observation ({id})",
            observation.alias.sdk_root
        ));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c8fd968e52f5112014d6f254befd44ca0e8cc2251a6a5c5b8a3280c0a48f8bb1 Supply native platform and serde system alias observations for verified comparison and rejection of extras.
fn system_mappings(selected: &Value, reply: &CapturePlan) -> Result<(), String> {
    let inputs = selected["environment"]["inputs"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default();
    let (_, expected_system) = super::retained_shape::validate_entries(
        (inputs.iter(), BTreeSet::new()),
        inputs.len(),
        |(mut rows, mut expected_system)| {
            let input = rows.next().ok_or("missing system input")?;
            let id = input["id"].as_str();
            let Some((id, declaration)) = crate::capture_mapping::required_alias(
                id,
                input.get("system_alias"),
                id.is_some_and(|id| reply.required.contains(id)),
            ) else {
                return Ok((rows, expected_system));
            };
            let location = input["location"].as_str().unwrap_or("<invalid location>");
            let fail = |message: &str| format!("E_INPUT_PATH: {location}: {message} ({id})");
            let observed = reply
                .system_aliases
                .get(id)
                .ok_or_else(|| fail("missing Linux alias observation"))?;
            let fixed: crate::files::SystemAlias = serde_json::from_value(declaration.clone())
                .map_err(|e| fail(&format!("invalid alias: {e}")))?;
            fixed.validate(
                reply
                    .selection
                    .as_ref()
                    .and_then(|s| s["platform"].as_str()),
            )?;
            fixed.validate(Some(&format!(
                "{}-{}",
                std::env::consts::OS,
                std::env::consts::ARCH
            )))?;
            super::files::admit_component(
                crate::capture_mapping::alias_mapping(
                    matches!(selected["schema_version"].as_u64(), Some(4 | 5))
                        && reply.schema == crate::SNAPSHOT_SCHEMA_V3,
                    input["presence"] == "present",
                    input.get("sdk_alias").is_some()
                        || input.get("relative_to_tool").is_some()
                        || input.get("relative_to_sysroot").is_some(),
                    reply.installed_paths.contains_key(id),
                    crate::files::is_digest(&observed.sha256),
                    selected["schema_version"] == 5
                        || input["sha256"].as_str() == Some(observed.sha256.as_str()),
                    fixed == observed.alias,
                    Some((
                        reply.sdk_aliases.contains_key(id),
                        selected["schema_version"] == 5
                            || input["length"].as_u64() == Some(observed.length),
                    )),
                ),
                || fail("registrar system alias differs from the fixed declaration"),
            )?;
            expected_system.insert(id);
            Ok::<_, String>((rows, expected_system))
        },
    )?;
    if let Some(id) = crate::capture_mapping::first_invalid(reply.system_aliases.iter(), |id, _| {
        expected_system.contains(id.as_str())
    }) {
        return Err(format!(
            "E_INPUT_PATH: unexpected system alias observation for {id}"
        ));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d63924317f3d7f0898e973e83c0325ee305d79499322913afb4a505002478ab1 Exchange FILEMAP and route JSON only after the verified findings check admits the impact.
pub fn selected_tests(
    commits: &Value,
    mut registries: Value,
    protocol: &Value,
    environment: &BTreeMap<String, String>,
    mut invoke: impl FnMut(&CommandSpec, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>), String>,
) -> Result<BTreeSet<String>, String> {
    let impact: FilemapSelection = query(
        "chrono-judge-filemap",
        "endpoint-tests",
        commits,
        protocol,
        environment,
        &mut invoke,
    )?;
    admit_findings(&impact.findings, || {
        Ok(format!(
            "E_COMPOSE_SELECTION: {}",
            serde_json::to_string(&impact.findings).map_err(|error| error.to_string())?
        ))
    })?;
    registries["tests"] = serde_json::json!(impact.tests);
    registries["retired_tests"] = serde_json::json!(impact.retired_tests);
    let env = BTreeMap::from([(
        "PATH".into(),
        environment.get("PATH").ok_or("route query PATH")?.clone(),
    )]);
    query(
        "chrono-judge-routes",
        "global-selection",
        &registries,
        protocol,
        &env,
        invoke,
    )
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CollectionInputs {
    pub base: BTreeSet<String>,
    pub candidate: BTreeSet<String>,
}

verus! {
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum DeltaScope<'a> {
    Detector,
    Collection,
    Unit(&'a str),
}

impl<'a> DeltaScope<'a> {
    pub fn from_options(scope: Option<&str>, unit: Option<&'a str>) -> (result: Result<Self, String>)
        ensures match result {
            Ok(Self::Detector) => scope.is_none() && unit.is_none(),
            Ok(Self::Collection) => (scope matches Some(s) && s@ == "collection"@) && unit.is_none(),
            Ok(Self::Unit(id)) => scope.is_none() && unit == Some(id) && id@.len() > 0,
            Err(message) => message@ == "E_USAGE: capture-delta accepts either --scope collection or --unit ID"@
                && match (scope, unit) {
                    (None, None) => false,
                    (Some(s), None) => s@ != "collection"@,
                    (None, Some(id)) => id@.len() == 0,
                    (Some(_), Some(_)) => true,
                },
        },
    {
        match (scope, unit) {
            (None, None) => Ok(Self::Detector),
            (Some(s), None) if s == "collection" => Ok(Self::Collection),
            (None, Some(id)) if !id.is_empty() => Ok(Self::Unit(id)),
            _ => Err("E_USAGE: capture-delta accepts either --scope collection or --unit ID".to_string()),
        }
    }
}
}

/// Share the checked selection sequence between the live producer and offline compose.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d473ffae6bb47fca9fde5424fbd612a0737abb4f5e690f60e510831f31837471 Encode the verified unit scope and selected IDs for the registration query.
pub fn collection_inputs(
    commits: &Value,
    mut registries: Value,
    protocol: &Value,
    environment: &BTreeMap<String, String>,
    scope: DeltaScope<'_>,
    mut invoke: impl FnMut(&CommandSpec, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>), String>,
) -> Result<CollectionInputs, String> {
    let selected = selected_tests(
        commits,
        registries.clone(),
        protocol,
        environment,
        &mut invoke,
    )?;
    let unit = route_scope(scope, !selected.is_empty())?;
    registries["selected"] = serde_json::json!(selected);
    if let Some(unit) = unit {
        registries["unit"] = serde_json::json!(unit);
    }
    let env = BTreeMap::from([(
        "PATH".into(),
        environment
            .get("PATH")
            .ok_or("collection query PATH")?
            .clone(),
    )]);
    query(
        "chrono-judge-registration",
        "collection-inputs-v1",
        &registries,
        protocol,
        &env,
        invoke,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b6df82ea1edb2974e3e6b0e5339fb2a825cd7863770ce48e546d860e6501ece2 Supply native process environment reads to verified credential filtering and ordered traversal.
pub(crate) fn registered_collection_inputs(
    root: &std::path::Path,
    config: &str,
    base: &str,
    candidate: &str,
    endpoints: &[Endpoint; 2],
    profile: &InputProfile,
    scope: DeltaScope<'_>,
) -> Result<CollectionInputs, String> {
    let [old, new] = endpoints;
    let effective = new.effective_config()?;
    let names = effective["environment"]["inherit"]
        .as_array()
        .ok_or("environment.inherit")?;
    let (_, mut environment) = super::retained_shape::validate_entries(
        (names.iter(), BTreeMap::new()),
        names.len(),
        |(mut rows, mut environment)| {
            let name = rows.next().ok_or("environment key")?;
            let name = name.as_str().ok_or("environment key")?;
            let value = inherited_variable(profile.credential_environment.contains(name), || {
                match std::env::var(name) {
                    Ok(value) => Ok(Some(value)),
                    Err(std::env::VarError::NotPresent) => Ok(None),
                    Err(_) => Err(format!("non UTF-8 inherited variable {name}")),
                }
            })?;
            if let Some(value) = value {
                environment.insert(name.to_owned(), value);
            }
            Ok::<_, String>((rows, environment))
        },
    )?;
    environment.insert(
        "PATH".into(),
        std::env::var("PATH").map_err(|error| error.to_string())?,
    );
    collection_inputs(
        &serde_json::json!({"config":config,"base":base,"candidate":candidate}),
        serde_json::json!({"config":config,"base":old.values,"candidate":new.values}),
        &effective["protocol"],
        &environment,
        scope,
        |spec, input| crate::command::run(root, spec, input),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8b868ebb5de1f7d7e9745077bca737880985c40f7e87c163a147f3cc49f5e60d Supply command output, JSON decoding and UTF-8 diagnostics to the verified response rule.
pub(crate) fn query<T: DeserializeOwned>(
    program: &str,
    operation: &str,
    endpoints: &Value,
    protocol: &Value,
    environment: &BTreeMap<String, String>,
    invoke: impl FnOnce(&CommandSpec, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>), String>,
) -> Result<T, String> {
    let command = CommandSpec {
        program: program.into(),
        args: vec![operation.into()],
        env: environment.clone(),
        timeout_seconds: protocol["timeout_seconds"]
            .as_u64()
            .ok_or("invalid route query timeout")?,
        output_limit_bytes: protocol["stdout_limit_bytes"]
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("invalid route query output bound")?,
    };
    let input = serde_json::to_vec(endpoints).map_err(|error| error.to_string())?;
    let (code, output, diagnostic) = invoke(&command, &input)?;
    response(
        code,
        || {
            serde_json::from_slice(&output)
                .map_err(|error| format!("invalid {operation} response: {error}"))
        },
        || {
            super::command::command_error(
                std::str::from_utf8(&diagnostic)
                    .map(|s| s.strip_suffix('\n').unwrap_or(s))
                    .map(|s| (s, s))
                    .map_err(|e| e.to_string()),
                || format!("{program} {operation} exited with {code}"),
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
pub struct Endpoint {
    pub values: BTreeMap<String, Value>,
    pub effective_path: String,
    pub selection: Option<Value>,
}

#[cfg(not(verus_keep_ghost))]
impl Endpoint {
    // verus-boundary 2835e557b0c4ff0f207431cfa2620eabd97854bb38c00db32be93aed1cd39243 Borrow the serde document at the endpoint's effective path or report the missing key.
    pub(crate) fn effective_config(&self) -> Result<&Value, String> {
        self.values
            .get(&self.effective_path)
            .ok_or_else(|| "missing effective config".into())
    }
}

/// Document-only registration and route APIs assemble declared shards themselves.
/// Supply their original root plus only the rows generated at this fixed endpoint.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d668850ab4c6df8f64267eb9b51e00db27a3b7c49b460b6c398f3bcfb5768a47 Project tree modes and FILEMAP JSON origins into the verified ordered reserved-row filter.
pub fn resolve_reservations(
    endpoint: &mut Endpoint,
    tree_entries: impl FnOnce() -> Result<Value, String>,
    project: impl FnOnce(&Value, &Value) -> Result<Value, String>,
) -> Result<(), String> {
    let config = endpoint.effective_config()?;
    let Some(path) = config["registries"]["filemap"].as_str() else {
        return Ok(());
    };
    let Some(root) = endpoint
        .values
        .get(path)
        .filter(|root| root.get("reserved_files").is_some())
    else {
        return Ok(());
    };
    let path = path.to_owned();
    let entries = tree_entries()?;
    let modes: BTreeMap<_, _> = entries
        .as_object()
        .ok_or("invalid fixed tree entries")?
        .iter()
        .map(|(file, entry)| {
            let mode = entry["mode"].as_str().ok_or("missing fixed tree mode")?;
            Ok((file, mode))
        })
        .collect::<Result<_, String>>()?;
    let request = serde_json::json!({"path":path,"projects_path":config["registries"]["projects"],
        "documents":endpoint.values,"tree":modes});
    let view = project(&request, &config["protocol"])?;
    let origins = view["file_origins"]
        .as_object()
        .ok_or("missing FILEMAP tree view origins")?;
    let rows = view["filemap"]["files"]
        .as_array()
        .ok_or("missing FILEMAP tree view rows")?;
    let mut resolved = root.clone();
    let root_object = resolved
        .as_object_mut()
        .ok_or("invalid registered FILEMAP root")?;
    root_object.remove("reserved_files");
    let files = root_object
        .get_mut("files")
        .and_then(Value::as_array_mut)
        .ok_or("missing registered FILEMAP rows")?;
    let _ = super::retained_shape::validate_entries(
        (rows.iter(), files),
        rows.len(),
        |(mut rows, files)| {
            let row = rows.next().ok_or("missing FILEMAP row")?;
            let name = row["path"].as_str().ok_or("missing FILEMAP row path")?;
            let origin = origins.get(name).ok_or("missing FILEMAP row origin")?;
            if projected_row(
                origin["path"].as_str() == Some(&path),
                origin["pointer"]
                    .as_str()
                    .is_some_and(|pointer| pointer.starts_with("/reserved_files/")),
            ) {
                files.push(row.clone());
            }
            Ok::<_, String>((rows, files))
        },
    )?;
    endpoint.values.insert(path, resolved);
    Ok(())
}

verus! {
pub(crate) const REGISTRY_VIEWS: [EndpointView; 2] = [
    EndpointView::Registry(CompositionEndpoint::Base),
    EndpointView::Registry(CompositionEndpoint::Candidate),
];
}

/// A single Git reader fixes the host configuration for all requested endpoints.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 964336b79a0c6b23684f793302a3fd8f310639ca6c29c1bad88298be51e22581 Drive the git-facts JSON pipes, wait for the process and supply snapshots to verified endpoint traversal.
pub(crate) fn endpoints<const N: usize>(
    root: &std::path::Path,
    config: &str,
    base: &str,
    candidate: &str,
    views: [EndpointView; N],
) -> Result<[Endpoint; N], String> {
    read_endpoints(root, config, base, candidate, views, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 79d961cc4a41165209688a3895739f011d9a31c5c82ac7fe6084980b2e848497 Bind canonical checkout directories to separate observation and candidate Git sessions.
pub(crate) fn baseline_endpoints(
    root: &std::path::Path,
    active: &std::path::Path,
    config: &str,
    base: &str,
    candidate: &str,
) -> Result<[Endpoint; 2], String> {
    super::files::admit_component(active.is_absolute(), || {
        "E_INPUT_SCOPE: absolute candidate root required".into()
    })?;
    let active = std::fs::canonicalize(active).map_err(|e| e.to_string())?;
    super::files::admit_component(active != root, || {
        "E_INPUT_SCOPE: separate base checkout required".into()
    })?;
    git_session(root, |exchange| verify_base_checkout(root, base, exchange))?;
    read_endpoints(
        &active,
        config,
        base,
        candidate,
        [
            EndpointView::Registry(CompositionEndpoint::Base),
            EndpointView::CheckedOut(CompositionEndpoint::Candidate),
        ],
        Some(root),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 821ca6516b538f5dbfec8a81d512e5b75d11fb3d14c076ea5e64e736b50a1be4 Pass the Runner checkout path and deferred HEAD comparisons to checked_checkout.
pub fn verify_base_checkout(
    root: &std::path::Path,
    base: &str,
    mut exchange: impl FnMut(Value) -> Result<Value, String>,
) -> Result<(), String> {
    exchange(serde_json::json!({"mode":"scoped","config":null,"candidate":base}))?;
    let top = exchange(serde_json::json!({"op":"checkout-root"}))
        .map(|value| value.as_str().map(std::path::Path::new) == Some(root));
    checked_checkout(top, || {
        let head = exchange(serde_json::json!({"op":"head"}))?;
        Ok(head.as_str().map(str::trim_end) == Some(base))
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9e953e244956d1aac91454dc455cc191a2ee8d07a80bc8e2f1928f66bc9bc1eb Supply snapshot keys to base_configuration and each checked filesystem read to original_bytes.
pub fn verify_base_files(
    root: &std::path::Path,
    config: &str,
    snapshot: &Value,
) -> Result<(), String> {
    let originals = snapshot["originals"]
        .as_object()
        .ok_or("missing original base files")?;
    let effective = snapshot["effective_path"]
        .as_str()
        .ok_or("missing base config path")?;
    base_configuration(
        originals.contains_key(config),
        originals.contains_key(effective),
    )?;
    let _ =
        super::retained_shape::validate_entries(originals.iter(), originals.len(), |mut rows| {
            let (path, text) = rows.next().ok_or("missing base file")?;
            let file = super::files::no_symlink_parents(root, path)?;
            let bytes = std::fs::read(file).map_err(|e| format!("{path}: {e}"))?;
            super::files::admit_component(
                original_bytes(text.as_str().map(str::as_bytes), &bytes),
                || format!("E_INPUT_SCOPE: base file differs: {path}"),
            )?;
            Ok::<_, String>(rows)
        })?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2165d8c3e1da89dbcbd99fa065bfb0e4417a7470159e2ee8e5de113700948103 Exchange JSON lines with the installed Runner and wait for its exit.
fn git_session<T>(
    root: &std::path::Path,
    action: impl FnOnce(&mut dyn FnMut(Value) -> Result<Value, String>) -> Result<T, String>,
) -> Result<T, String> {
    use std::io::BufReader;
    use std::process::{Command, Stdio};
    let mut command = Command::new("chrono-harness");
    command
        .env_remove(chrono_bulk::ENV)
        .arg("git-facts-v1")
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped());
    #[cfg(feature = "test-support")]
    if let Some(reply) = crate::test_support::GIT_REPLY.get() {
        return action(&mut |request| reply(&command, request));
    }
    let mut process = command
        .spawn()
        .map_err(|error| format!("chrono-harness git-facts-v1: {error}"))?;
    let stdin = process.stdin.take().expect("piped stdin");
    let stdout = BufReader::new(process.stdout.take().expect("piped stdout"));
    git_conversation(stdin, stdout, || process.wait(), action)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 785535d5d3cb9f430c655203541f5316e15c65c8a2a7b418a118abe6847f1979 Bind Git JSON replies and the native child exit to verified decoding and session error precedence.
pub fn git_conversation<T>(
    mut stdin: impl std::io::Write,
    mut stdout: impl std::io::BufRead,
    wait: impl FnOnce() -> std::io::Result<std::process::ExitStatus>,
    action: impl FnOnce(&mut dyn FnMut(Value) -> Result<Value, String>) -> Result<T, String>,
) -> Result<T, String> {
    use super::artifacts::{close_and_wait, decode_response, json_line};
    let mut exchange = |request: Value| {
        decode_response(
            json_line(Some(&mut stdin), &mut stdout, &request),
            |line| {
                serde_json::from_str::<Result<Value, String>>(&line)
                    .map_err(|error| format!("invalid git facts: {error}"))?
            },
            || "git-facts-v1 ended before its response".into(),
        )
    };
    let result = action(&mut exchange);
    let wait = close_and_wait(stdin, drop, wait)
        .map_err(|error| error.to_string())
        .map(|status| {
            (!status.success()).then(|| format!("chrono-harness git-facts-v1: {status}"))
        });
    session_result(result, wait)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 102026bb334dfad1bb35a7690fc8367238e9d5eb36f9956af30f26b5b7e01d2c Feed fixed Runner snapshots and file observations into endpoint traversal and reservation resolution.
fn read_endpoints<const N: usize>(
    root: &std::path::Path,
    config: &str,
    base: &str,
    candidate: &str,
    views: [EndpointView; N],
    baseline: Option<&std::path::Path>,
) -> Result<[Endpoint; N], String> {
    let endpoints = git_session(root, |exchange| {
        exchange_views(
            config,
            base,
            candidate,
            views,
            baseline,
            exchange,
            |request, protocol| {
                let env = BTreeMap::from([(
                    "PATH".into(),
                    std::env::var("PATH").map_err(|e| e.to_string())?,
                )]);
                query(
                    "chrono-judge-registration",
                    "filemap-tree-view-v1",
                    request,
                    protocol,
                    &env,
                    |spec, input| crate::command::run(root, spec, input),
                )
            },
        )
    })?;
    endpoints
        .try_into()
        .map_err(|_| "missing registry endpoint".into())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 84fed0d60d12a136389e8e4bfc32c6a162cb8563c9b063235d989524680c3d53 Supply Git JSON and the FILEMAP response to the verified view, original check and ordered traversal.
pub fn exchange_views<const N: usize>(
    config: &str,
    base: &str,
    candidate: &str,
    views: [EndpointView; N],
    baseline: Option<&std::path::Path>,
    exchange: &mut dyn FnMut(Value) -> Result<Value, String>,
    project: impl Fn(&Value, &Value) -> Result<Value, String>,
) -> Result<Vec<Endpoint>, String> {
    exchange(
        serde_json::json!({"mode":"config","config":config,"base":base,"candidate":candidate}),
    )?;
    let (_, _, endpoints) = super::retained_shape::validate_entries(
        (views.into_iter(), exchange, Vec::with_capacity(N)),
        N,
        |(mut views, exchange, mut endpoints)| {
            let view = views.next().ok_or("missing registry endpoint")?;
            let (op, endpoint) = view.request();
            let result = exchange(serde_json::json!({"op":op,"endpoint":endpoint.name()}))?;
            check_originals(baseline, endpoint, |checkout| {
                verify_base_files(checkout, config, &result)
            })?;
            let mut snapshot = serde_json::from_value(result)
                .map_err(|error| format!("invalid registry endpoint: {error}"))?;
            resolve_reservations(
                &mut snapshot,
                || {
                    exchange(serde_json::json!({
                        "op":"tree-entries","endpoint":endpoint.name(),
                        "retain_output_modes": retain_output_modes(endpoint)
                    }))
                },
                &project,
            )?;
            endpoints.push(snapshot);
            Ok::<_, String>((views, exchange, endpoints))
        },
    )?;
    Ok(endpoints)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct InputProfile {
    pub credential_environment: BTreeSet<String>,
    pub has_execution_units: Option<bool>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 10aa45d0a71e14a83c4585b802ce85017786ec66d6523a0181aff289992af8ad Forward the host PATH and profile query to Registration.
pub(crate) fn input_profile(
    root: &std::path::Path,
    config: &Value,
    inspect: bool,
) -> Result<InputProfile, String> {
    input_profile_with(config, inspect, |spec, input| {
        crate::command::run(root, spec, input)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5f14b5586ba2fb53367f763b9faa01c84e8e7da56b4e25315f4968137584dc0a Forward the profile JSON to the registered command boundary.
pub(crate) fn input_profile_with(
    config: &Value,
    inspect: bool,
    invoke: impl FnOnce(&CommandSpec, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>), String>,
) -> Result<InputProfile, String> {
    query(
        "chrono-judge-registration",
        "input-profile-v1",
        &serde_json::json!({"config":config,"inspect_execution_units":inspect}),
        &config["protocol"],
        &BTreeMap::from([(
            "PATH".into(),
            std::env::var("PATH").map_err(|e| e.to_string())?,
        )]),
        invoke,
    )
}
