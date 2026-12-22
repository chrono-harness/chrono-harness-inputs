//! Snapshot wire format accepted by offline input transport.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub enum FieldError<'a> { Missing(usize), Unexpected(&'a str) }

pub(crate) fn unknown_field(required: &[&str], optional: &[&str], key: &str) -> (unknown: bool)
    ensures unknown == (!(exists|i: int| 0 <= i < required.len() && (#[trigger] required@[i])@ == key@)
        && !(exists|i: int| 0 <= i < optional.len() && (#[trigger] optional@[i])@ == key@)),
{
    !field_declared(required, key) && !field_declared(optional, key)
}

pub(crate) fn checked_fields<T, F: FnOnce(FieldError) -> String>(
    object: T, error: Option<FieldError>, render: F,
) -> (out: Result<T, String>)
    requires error matches Some(e) ==> render.requires((e,)),
    ensures match error {
        None => out == Ok::<T, String>(object),
        Some(e) => out matches Err(message) && render.ensures((e,), message),
    },
{
    match error { None => Ok(object), Some(e) => Err(render(e)) }
}

pub(crate) fn bind_selector(schema: Option<&str>, platform: Option<&str>, trimmed: Option<&str>,
    entry_matches: bool, config_matches: bool, same_path: bool) -> (out: Result<(), String>)
    ensures out.is_ok() == ((schema matches Some(s) && s@ == "chrono-registry-selection/v1"@)
        && (platform matches Some(name) && name@.len() > 0
            && (trimmed matches Some(t) && t@ == name@))
        && entry_matches && config_matches && !same_path),
        out matches Err(e) ==> e@ == "E_INPUT_SNAPSHOT: invalid selector binding schema"@,
{
    if (match schema { Some(s) => s == "chrono-registry-selection/v1", None => false })
        && (match (platform, trimmed) { (Some(name), Some(t)) => !name.is_empty() && t == name, _ => false })
        && entry_matches && config_matches && !same_path {
        Ok(())
    } else { Err("E_INPUT_SNAPSHOT: invalid selector binding schema".to_string()) }
}

pub(crate) fn alias_error<F: FnOnce(String) -> String>(
    system: bool, error: String, attach: F,
) -> (out: String)
    requires system ==> attach.requires((error,)),
    ensures if system { attach.ensures((error,), out) } else { out == error },
{
    if system { attach(error) } else { error }
}

fn registry_path<'a, F: FnOnce(&'a str) -> Result<(), String>>(
    field: Option<Option<&'a str>>, check: F,
) -> (result: Result<(), String>)
    requires forall|p: &'a str| field == Some(Some(p)) ==> check.requires((p,)),
    ensures match field {
        None => result.is_ok(),
        Some(None) => result matches Err(e)
            && e@ == "E_INPUT_SNAPSHOT: selector registry path must be a string"@,
        Some(Some(p)) => check.ensures((p,), result),
    },
{
    match field {
        None => Ok(()),
        Some(None) => Err("E_INPUT_SNAPSHOT: selector registry path must be a string".to_string()),
        Some(Some(path)) => check(path),
    }
}

pub fn field_declared(names: &[&str], key: &str) -> (found: bool)
    ensures found == (exists|i: int| 0 <= i < names.len() && (#[trigger] names@[i])@ == key@),
{
    let mut i = 0;
    while i < names.len()
        invariant i <= names.len(), forall|j: int| 0 <= j < i ==> (#[trigger] names@[j])@ != key@,
        decreases names.len() - i,
    {
        if names[i] == key { return true; }
        i += 1;
    }
    false
}

/// Unknown fields are read in the deserializer's iteration order, after all required lookups.
pub fn first_field_error<'a, P, U>(required: &[&str], present: P, unexpected: U)
    -> (error: Option<FieldError<'a>>)
    where P: Fn(&str) -> bool, U: FnOnce() -> Option<&'a str>,
    requires forall|name: &str| present.requires((name,)),
        (forall|j: int| 0 <= j < required.len()
            ==> #[trigger] present.ensures((required@[j],), true)) ==> unexpected.requires(()),
    ensures match error {
        Some(FieldError::Missing(i)) => i < required.len()
            && present.ensures((required@[i as int],), false)
            && forall|j: int| 0 <= j < i ==> #[trigger] present.ensures((required@[j],), true),
        other => (forall|j: int| 0 <= j < required.len()
            ==> #[trigger] present.ensures((required@[j],), true))
            && match other {
                Some(FieldError::Unexpected(name)) => unexpected.ensures((), Some(name)),
                None => unexpected.ensures((), None),
                _ => false,
            },
    },
{
    let mut i = 0;
    while i < required.len()
        invariant i <= required.len(), forall|name: &str| present.requires((name,)),
            forall|j: int| 0 <= j < i ==> #[trigger] present.ensures((required@[j],), true),
        decreases required.len() - i,
    {
        if !present(required[i]) { return Some(FieldError::Missing(i)); }
        i += 1;
    }
    match unexpected() {
        Some(name) => Some(FieldError::Unexpected(name)),
        None => None,
    }
}

/// An acquisition credential is redacted without even reading its live value.
pub fn capture_inherited_environment<T, F: FnOnce() -> T>(credential: bool, read: F) -> (out: Option<T>)
    requires !credential ==> read.requires(()),
    ensures match out {
        None => credential,
        Some(value) => !credential && read.ensures((), value),
    },
{
    if credential { None } else { Some(read()) }
}

pub fn environment_key_registered(inherited: bool, configured: bool) -> (allowed: bool)
    ensures allowed == (inherited || configured),
{
    inherited || configured
}

#[derive(Clone, Copy)]
pub enum EnvironmentObservation { Missing, Null, Text }

/// A present JSON null records redaction. A missing key does not.
fn environment_observation(is_null: Option<bool>) -> (observation: EnvironmentObservation)
    ensures observation == match is_null {
        None => EnvironmentObservation::Missing,
        Some(true) => EnvironmentObservation::Null,
        Some(false) => EnvironmentObservation::Text,
    },
{
    match is_null {
        None => EnvironmentObservation::Missing,
        Some(true) => EnvironmentObservation::Null,
        Some(false) => EnvironmentObservation::Text,
    }
}

#[derive(Clone, Copy)]
pub struct InheritedEnvironment<'a> {
    pub key: &'a str,
    pub credential: bool,
    pub observed: EnvironmentObservation,
}

pub enum EnvironmentBindingError<'a> { Unregistered(&'a str), Credential, Missing(&'a str) }

pub open spec fn inherited_environment_valid(row: InheritedEnvironment) -> bool {
    if row.credential { row.observed == EnvironmentObservation::Null }
    else { row.observed != EnvironmentObservation::Missing }
}

/// Check all extra keys first, then reject the first missing or unredacted inherited value.
pub fn admit_environment_binding<'a>(captured: &[(&'a str, bool)], inherited: &[InheritedEnvironment<'a>])
    -> (out: Result<(), EnvironmentBindingError<'a>>)
    ensures match out {
        Err(EnvironmentBindingError::Unregistered(key)) =>
            exists|i: int| 0 <= i < captured.len() && #[trigger] captured@[i] == (key, false)
                && forall|j: int| 0 <= j < i ==> (#[trigger] captured@[j]).1,
        other => (forall|i: int| 0 <= i < captured.len() ==> (#[trigger] captured@[i]).1)
            && match other {
                Err(EnvironmentBindingError::Credential) =>
                    exists|i: int| 0 <= i < inherited.len() && !inherited_environment_valid(#[trigger] inherited@[i])
                        && inherited@[i].credential
                        && forall|j: int| 0 <= j < i ==> inherited_environment_valid(#[trigger] inherited@[j]),
                Err(EnvironmentBindingError::Missing(key)) =>
                    exists|i: int| 0 <= i < inherited.len() && !inherited_environment_valid(#[trigger] inherited@[i])
                        && !inherited@[i].credential && inherited@[i].key == key
                        && forall|j: int| 0 <= j < i ==> inherited_environment_valid(#[trigger] inherited@[j]),
                Ok(()) => forall|i: int| 0 <= i < inherited.len() ==> inherited_environment_valid(#[trigger] inherited@[i]),
                _ => false,
            },
    },
{
    if let Some(key) = super::first_unsatisfied(captured) {
        return Err(EnvironmentBindingError::Unregistered(key));
    }
    let mut index = 0;
    while index < inherited.len()
        invariant index <= inherited.len(),
            forall|i: int| 0 <= i < inherited.len() && i < index ==> inherited_environment_valid(#[trigger] inherited@[i]),
            forall|i: int| 0 <= i < captured.len() ==> (#[trigger] captured@[i]).1,
        decreases inherited.len() - index,
    {
        let row = inherited[index];
        if row.credential {
            if !matches!(row.observed, EnvironmentObservation::Null) {
                return Err(EnvironmentBindingError::Credential);
            }
        } else if matches!(row.observed, EnvironmentObservation::Missing) {
            return Err(EnvironmentBindingError::Missing(row.key));
        }
        index += 1;
    }
    Ok(())
}

}

#[cfg(not(verus_keep_ghost))]
use super::files as wire;
#[cfg(not(verus_keep_ghost))]
use super::files::{relative_path, valid_host_state_path};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Map, Value};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeSet;

#[cfg(not(verus_keep_ghost))]
use super::retained_shape::{self, Version};
pub use super::retained_shape::{SNAPSHOT_SCHEMA, SNAPSHOT_SCHEMA_V2, SNAPSHOT_SCHEMA_V3};

verus! {
pub(crate) fn snapshot_schema_for(version: u64, has_selector: bool) -> (schema: &'static str)
    ensures schema@ == if has_selector { "chrono-input-snapshot/v3"@ }
        else if version == 1 { "chrono-input-snapshot/v1"@ } else { "chrono-input-snapshot/v2"@ },
{
    if has_selector { SNAPSHOT_SCHEMA_V3 }
    else if version == 1 { SNAPSHOT_SCHEMA }
    else { SNAPSHOT_SCHEMA_V2 }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary dc5f0ba2e93c1f0a87f3b82900966d61e85129ec99748c1453d581b13bf6b3c6 Supply serde object keys to the verified field checks and render the first diagnostic.
fn fields<'a>(
    value: &'a Value,
    required: &[&str],
    optional: &[&str],
    context: &str,
) -> Result<&'a Map<String, Value>, String> {
    let object = value
        .as_object()
        .ok_or_else(|| format!("{context}: expected object"))?;
    let error = first_field_error(
        required,
        |name| object.contains_key(name),
        || {
            retained_shape::validate_entries(object.keys(), object.len(), |mut keys| {
                if let Some(key) = keys.next() {
                    if unknown_field(required, optional, key) {
                        return Err(key.as_str());
                    }
                }
                Ok(keys)
            })
            .err()
        },
    );
    checked_fields(object, error, |error| match error {
        FieldError::Missing(index) => format!("{context}: missing field {}", required[index]),
        FieldError::Unexpected(name) => format!("{context}: unknown field {name}"),
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 282251a9b10e82ed2ebd9dff94f7ad60179e96670ec20e253895e9197150b901 Project the registry JSON and path observations into the selector and address checks.
fn selector(value: &Value) -> Result<(), String> {
    let path = value["effective_config_path"]
        .as_str()
        .ok_or("E_INPUT_SNAPSHOT: missing effective config path")?;
    relative_path(path)?;
    let selection = fields(
        &value["selection"],
        &["schema", "path", "platform", "config_path"],
        &["registry_path"],
        "E_INPUT_SNAPSHOT: invalid selector binding",
    )?;
    let platform = selection["platform"].as_str();
    bind_selector(
        selection["schema"].as_str(),
        platform,
        platform.map(str::trim),
        selection["path"] == value["config_path"],
        selection["config_path"] == path,
        selection["path"] == path,
    )?;
    let entry = selection["path"]
        .as_str()
        .ok_or("E_INPUT_SNAPSHOT: selector path must be a string")?;
    relative_path(entry)?;
    registry_path(
        selection.get("registry_path").map(Value::as_str),
        relative_path,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cea5ccb9fb4bda762bef93807bb1cf511d8485bef3eace1d06c613c9180309df Render the input ID for the verified system-alias diagnostic.
pub(crate) fn file_error(id: &str, record: &Value, error: String) -> String {
    alias_error(record.get("system_alias").is_some(), error, |error| {
        format!("{error} (input {id})")
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3d0cf433cc4478b1f6db2614f8e2acf5e7f562db8f838c69f951c32bae4e3921 Supply JSON projections and serde alias decoders to the verified record validators.
fn file(value: &Value, version: Version, platform: Option<&str>) -> Result<(), String> {
    let context = "E_INPUT_BLOB";
    let representation = retained_shape::representation(
        value.get("absent").is_some(),
        value.get("bytes").is_some(),
        value.get("blob").is_some(),
    )?;
    retained_shape::validate_record(
        representation,
        version,
        || {
            fields(value, &["absent"], &[], context)?;
            retained_shape::admit_absent(version, value["absent"].as_bool())?;
            Ok(())
        },
        || {
            fields(value, &["bytes"], &[], context)?;
            retained_shape::admit_bytes(value["bytes"].as_array().map(|bytes| {
                retained_shape::first_bad_byte(bytes, |n| retained_shape::is_byte(n.as_u64()))
            }))
        },
        |optional| {
            fields(value, &["blob", "sha256", "length"], optional, context)?;
            retained_shape::admit_reference(
                value["blob"].as_str().is_some_and(valid_host_state_path),
                value["sha256"].as_str().is_some_and(wire::is_digest),
                value["length"].is_u64(),
            )?;
            retained_shape::validate_alias(
                value.get("system_alias"),
                value.get("sdk_alias"),
                |alias| {
                    let alias: crate::files::SystemAlias = serde_json::from_value(alias.clone())
                        .map_err(|e| format!("{context}: invalid Linux system alias: {e}"))?;
                    alias.validate(platform)
                },
                |alias| {
                    let alias: wire::SdkAlias =
                        serde_json::from_value(alias.clone()).map_err(|error| {
                            format!("{context}: invalid SDK alias evidence: {error}")
                        })?;
                    alias.validate(platform)
                },
            )
        },
    )
}

/// Admit every record before the transport attempts any file I/O.
#[cfg(not(verus_keep_ghost))]
// verus-boundary cab16d537c8fb06f8987d00b4b808b2ef4aa759cd687653069fe25c94bfab920 Supply serde header fields and exact-sized environment and file cursors to the verified validators.
pub fn snapshot_shape(value: &Value) -> Result<(), String> {
    fields(
        value,
        &[
            "schema",
            "commit",
            "config_path",
            "config_digest",
            "environment",
            "files",
        ],
        &["effective_config_path", "selection"],
        "E_INPUT_SNAPSHOT",
    )?;
    let version = retained_shape::version(
        value["schema"].as_str(),
        value.get("selection").is_some(),
        value.get("effective_config_path").is_some(),
    )?;
    retained_shape::require_selector(version, || selector(value))?;
    wire::full_oid(
        value["commit"]
            .as_str()
            .ok_or("E_INPUT_SNAPSHOT: invalid commit")?
            .as_bytes(),
    )?;
    relative_path(
        value["config_path"]
            .as_str()
            .ok_or("E_INPUT_SNAPSHOT: invalid config path")?,
    )?;
    retained_shape::admit_config_digest(
        value["config_digest"].as_str().is_some_and(wire::is_digest),
    )?;
    let env = value["environment"]
        .as_object()
        .ok_or("E_INPUT_SNAPSHOT: invalid environment")?;
    let _ = retained_shape::validate_entries(env.iter(), env.len(), |mut rows| {
        let (key, val) = rows.next().ok_or("E_INPUT_SNAPSHOT: invalid environment")?;
        retained_shape::admit_environment_entry(key, val.is_string(), val.is_null())?;
        Ok::<_, String>(rows)
    })?;
    let files = value["files"]
        .as_object()
        .ok_or("E_INPUT_SNAPSHOT: invalid files")?;
    let _ = retained_shape::validate_entries(files.iter(), files.len(), |mut rows| {
        let (id, record) = rows.next().ok_or("E_INPUT_SNAPSHOT: invalid files")?;
        retained_shape::admit_file_entry(id, || {
            file(record, version, value["selection"]["platform"].as_str())
                .map_err(|error| file_error(id, record, error))
        })?;
        Ok::<_, String>(rows)
    })?;
    Ok(())
}

/// Compose binds captured values to the endpoint and does not materialize a process environment.
#[cfg(not(verus_keep_ghost))]
// verus-boundary f6ae317abb1b436d422778a2f512b855cf1196fcb90e737a06923302903e29df Project JSON cursors and BTreeSet membership into the verified environment and first-error checks.
pub fn bind_environment(
    credentials: &BTreeSet<String>,
    config: &Value,
    captured: &Value,
) -> Result<(), String> {
    let env = &config["environment"];
    let values = env["values"].as_object().ok_or("environment values")?;
    let _ = retained_shape::validate_entries(values.iter(), values.len(), |mut rows| {
        let (key, val) = rows.next().ok_or("environment values")?;
        retained_shape::admit_config_value(key.as_bytes(), val.is_string())?;
        Ok::<_, String>(rows)
    })?;
    let names = env["inherit"].as_array().ok_or("inherit missing")?;
    let (_, inherited) = retained_shape::validate_entries(
        (names.iter(), BTreeSet::new()),
        names.len(),
        |(mut rows, mut seen)| {
            let key = retained_shape::inherited_key(rows.next().and_then(Value::as_str))?;
            retained_shape::admit_inherited_key(seen.insert(key), || {
                format!("duplicate ID {key}")
            })?;
            Ok::<_, String>((rows, seen))
        },
    )?;
    let captured = captured
        .as_object()
        .ok_or("E_INPUT_SNAPSHOT: invalid environment")?;
    let captured_keys: Vec<_> = captured
        .keys()
        .map(|key| {
            (
                key.as_str(),
                environment_key_registered(
                    inherited.contains(key.as_str()),
                    values.contains_key(key),
                ),
            )
        })
        .collect();
    let inherited: Vec<_> = inherited
        .iter()
        .map(|key| InheritedEnvironment {
            key,
            credential: credentials.contains(*key),
            observed: environment_observation(captured.get(*key).map(Value::is_null)),
        })
        .collect();
    admit_environment_binding(&captured_keys, &inherited).map_err(|error| match error {
        EnvironmentBindingError::Unregistered(key) => {
            format!("unregistered retained environment variable {key}")
        }
        EnvironmentBindingError::Credential => {
            "acquisition credentials cannot be retained as business environment inputs".into()
        }
        EnvironmentBindingError::Missing(key) => {
            format!("missing retained environment variable {key}")
        }
    })
}
