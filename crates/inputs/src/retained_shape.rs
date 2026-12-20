//! Admission decisions shared by offline and composition snapshot readers.
use vstd::prelude::*;

verus! {

#[verifier::prophetic]
pub open spec fn validated_prefix<S, F: Fn(S) -> Result<S, String>>(
    start: S, states: Seq<S>, next: F,
) -> bool {
    states.len() > 0 && states[0] == start &&
        forall|j: int| 0 <= j < states.len() - 1 ==>
            #[trigger] next.ensures((states[j],), Ok::<S, String>(states[j + 1]))
}

/// Advance a deserializer cursor in order, stopping at its first error.
/// The sequence of successful cursor positions is proof-only.
pub fn validate_entries<S, F: Fn(S) -> Result<S, String>>(start: S, count: usize, next: F)
    -> (out: Result<S, String>)
    requires forall|cursor: S| next.requires((cursor,)),
    ensures exists|states: Seq<S>| #[trigger] validated_prefix(start, states, next)
        && match out {
            Ok(cursor) => states.len() == count + 1 && states.last() == cursor,
            Err(e) => states.len() <= count && next.ensures((states.last(),), Err::<S, String>(e)),
        },
{
    let ghost states = seq![start];
    let mut cursor = start;
    let mut i = 0usize;
    while i < count
        invariant i <= count, states.len() == i + 1, states.last() == cursor,
            validated_prefix(start, states, next),
            forall|s: S| next.requires((s,)),
        decreases count - i,
    {
        let ghost previous = cursor;
        match next(cursor) {
            Err(e) => {
                assert(next.ensures((states.last(),), Err::<S, String>(e)));
                assert(validated_prefix(start, states, next));
                return Err(e);
            },
            Ok(new_cursor) => {
                assert(next.ensures((previous,), Ok::<S, String>(new_cursor)));
                proof {
                    let old_states = states;
                    states = states.push(new_cursor);
                    assert forall|j: int| 0 <= j < states.len() - 1 implies
                        #[trigger] next.ensures((states[j],), Ok::<S, String>(states[j + 1])) by {
                        if j < old_states.len() - 1 {
                            assert(next.ensures((old_states[j],), Ok::<S, String>(old_states[j+1])));
                        }
                    }
                }
                cursor = new_cursor;
            },
        }
        i += 1;
    }
    assert(validated_prefix(start, states, next));
    Ok(cursor)
}

/// The host supplies UTF-8, while lengths and the hexadecimal alphabet are byte-based.
pub enum IdentityKind { Commit, Digest }

pub open spec fn lower_hex(b: u8) -> bool {
    48 <= b <= 57 || 97 <= b <= 102
}

pub open spec fn identity(s: Seq<u8>, kind: IdentityKind) -> bool {
    (forall|j: int| 0 <= j < s.len() ==> lower_hex(#[trigger] s[j]))
    && match kind {
        IdentityKind::Digest => s.len() == 64,
        IdentityKind::Commit => (s.len() == 40 || s.len() == 64)
            && (exists|j: int| 0 <= j < s.len() && #[trigger] s[j] != 48),
    }
}

pub fn valid_identity(s: &[u8], kind: IdentityKind) -> (valid: bool)
    ensures valid == identity(s@, kind),
{
    let commit = match kind { IdentityKind::Commit => true, IdentityKind::Digest => false };
    if s.len() != 64 && !(commit && s.len() == 40) { return false; }
    let mut i = 0;
    let mut nonzero = false;
    while i < s.len()
        invariant i <= s.len(),
            forall|j: int| 0 <= j < i ==> lower_hex(#[trigger] s[j]),
            nonzero == (exists|j: int| 0 <= j < i && #[trigger] s[j] != 48),
        decreases s.len() - i,
    {
        let b=s[i];
        if !((48 <= b && b <= 57) || (97 <= b && b <= 102)) { return false; }
        if b != 48 { nonzero = true; }
        i += 1;
    }
    !commit || nonzero
}

pub const SNAPSHOT_SCHEMA: &'static str = "chrono-input-snapshot/v1";
pub const SNAPSHOT_SCHEMA_V2: &'static str = "chrono-input-snapshot/v2";
pub const SNAPSHOT_SCHEMA_V3: &'static str = "chrono-input-snapshot/v3";

#[derive(Clone, Copy)]
pub enum Version { V1, V2, V3 }

pub fn require_selector<F: FnOnce() -> Result<(), String>>(version: Version, check: F)
    -> (out: Result<(), String>)
    requires version is V3 ==> check.requires(()),
    ensures if version is V3 { check.ensures((), out) } else { out.is_ok() },
{
    match version { Version::V3 => check(), _ => Ok(()) }
}

pub fn admit_config_digest(valid: bool) -> (out: Result<(), String>)
    ensures out.is_ok() == valid,
        out matches Err(e) ==> e@ == "E_INPUT_SNAPSHOT: invalid config digest"@,
{
    if valid { Ok(()) } else { Err("E_INPUT_SNAPSHOT: invalid config digest".to_string()) }
}

pub fn admit_environment_entry(key: &str, text: bool, null: bool) -> (out: Result<(), String>)
    ensures out.is_ok() == (key@.len() > 0 && (text || null)),
        out matches Err(e) ==> e@ == "E_INPUT_SNAPSHOT: environment values must be strings or null"@,
{
    if !key.is_empty() && (text || null) { Ok(()) }
    else { Err("E_INPUT_SNAPSHOT: environment values must be strings or null".to_string()) }
}

pub fn admit_config_value(key: &[u8], text: bool) -> (out: Result<(), String>)
    ensures out.is_ok() == (text && key.len() > 0 && forall|i: int| 0 <= i < key.len()
        ==> #[trigger] key@[i] != 61 && key@[i] != 0),
        out matches Err(e) ==> e@ == "invalid environment value"@,
{
    if key.is_empty() || !text { return Err("invalid environment value".to_string()); }
    let mut i = 0;
    while i < key.len()
        invariant text, key.len() > 0, i <= key.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] key@[j] != 61 && key@[j] != 0,
        decreases key.len() - i,
    {
        if key[i] == b'=' || key[i] == 0 { return Err("invalid environment value".to_string()); }
        i += 1;
    }
    Ok(())
}

pub fn inherited_key(key: Option<&str>) -> (out: Result<&str, &'static str>)
    ensures match out {
        Ok(s) => key == Some(s) && s@.len() > 0,
        Err(e) => e@ == "inherit key"@ && !(key matches Some(s) && s@.len() > 0),
    },
{
    match key { Some(s) if !s.is_empty() => Ok(s), _ => Err("inherit key") }
}

pub fn admit_inherited_key<F: FnOnce() -> String>(inserted: bool, duplicate: F) -> (out: Result<(), String>)
    requires !inserted ==> duplicate.requires(()),
    ensures out.is_ok() == inserted,
        out matches Err(e) ==> duplicate.ensures((), e),
{
    if inserted { Ok(()) } else { Err(duplicate()) }
}

pub fn admit_file_entry<F: FnOnce() -> Result<(), String>>(id: &str, validate: F)
    -> (out: Result<(), String>)
    requires id@.len() > 0 ==> validate.requires(()),
    ensures if id@.len() == 0 { out matches Err(e) && e@ == "E_INPUT_SNAPSHOT: empty file ID"@ }
        else { validate.ensures((), out) },
{
    if id.is_empty() { Err("E_INPUT_SNAPSHOT: empty file ID".to_string()) }
    else { validate() }
}

pub fn version(schema: Option<&str>, selection: bool, effective: bool) -> (out: Result<Version, &'static str>)
    ensures match out {
        Ok(Version::V1) => schema matches Some(s) && s@ == "chrono-input-snapshot/v1"@ && !selection && !effective,
        Ok(Version::V2) => schema matches Some(s) && s@ == "chrono-input-snapshot/v2"@ && !selection && !effective,
        Ok(Version::V3) => schema matches Some(s) && s@ == "chrono-input-snapshot/v3"@,
        Err(message) => {
            if schema matches Some(s) && (s@ == "chrono-input-snapshot/v1"@ || s@ == "chrono-input-snapshot/v2"@) {
                (selection || effective) && message@ == "E_INPUT_SNAPSHOT: selection binding requires snapshot v3"@
            } else {
                !(schema matches Some(s) && s@ == "chrono-input-snapshot/v3"@)
                    && message@ == "E_INPUT_SNAPSHOT: unsupported snapshot schema"@
            }
        }
    },
{
    proof {
        reveal_strlit("chrono-input-snapshot/v1"); reveal_strlit("chrono-input-snapshot/v2");
        reveal_strlit("chrono-input-snapshot/v3");
        assert("chrono-input-snapshot/v3"@[23] != "chrono-input-snapshot/v1"@[23]);
        assert("chrono-input-snapshot/v3"@[23] != "chrono-input-snapshot/v2"@[23]);
    }
    let Some(text) = schema else { return Err("E_INPUT_SNAPSHOT: unsupported snapshot schema"); };
    if text == SNAPSHOT_SCHEMA_V3 { return Ok(Version::V3); }
    let v = if text == SNAPSHOT_SCHEMA { Version::V1 }
        else if text == SNAPSHOT_SCHEMA_V2 { Version::V2 }
        else { return Err("E_INPUT_SNAPSHOT: unsupported snapshot schema"); };
    if selection || effective { return Err("E_INPUT_SNAPSHOT: selection binding requires snapshot v3"); }
    Ok(v)
}

pub enum Representation { Absent, Bytes, Blob }

pub fn validate_record<A, B, R>(kind: Representation, version: Version, absent: A, bytes: B, blob: R)
    -> (out: Result<(), String>)
    where A: FnOnce() -> Result<(), String>, B: FnOnce() -> Result<(), String>,
        R: FnOnce(&[&str]) -> Result<(), String>
    requires absent.requires(()), bytes.requires(()), forall|keys: &[&str]| blob.requires((keys,)),
    ensures match kind {
        Representation::Absent => absent.ensures((), out),
        Representation::Bytes => bytes.ensures((), out),
        Representation::Blob => exists|keys: &[&str]| #[trigger] blob.ensures((keys,), out)
            && if version is V3 {
                keys.len() == 2 && keys@[0]@ == "sdk_alias"@ && keys@[1]@ == "system_alias"@
            } else { keys.len() == 0 },
    },
{
    match kind {
        Representation::Absent => absent(),
        Representation::Bytes => bytes(),
        Representation::Blob => {
            if matches!(version, Version::V3) { blob(&["sdk_alias", "system_alias"]) }
            else { blob(&[]) }
        },
    }
}

pub fn representation(absent: bool, bytes: bool, blob: bool) -> (out: Result<Representation, &'static str>)
    ensures match out {
        Ok(Representation::Absent) => absent,
        Ok(Representation::Bytes) => !absent && bytes && !blob,
        Ok(Representation::Blob) => !absent && !bytes && blob,
        Err(message) => !absent && bytes == blob && message@ == "E_INPUT_BLOB: expected exactly one bytes or blob representation"@,
    },
{
    if absent { Ok(Representation::Absent) }
    else if bytes && !blob { Ok(Representation::Bytes) }
    else if blob && !bytes { Ok(Representation::Blob) }
    else { Err("E_INPUT_BLOB: expected exactly one bytes or blob representation") }
}

pub fn admit_absent(version: Version, value: Option<bool>) -> (out: Result<(), &'static str>)
    ensures match out {
        Ok(()) => value == Some(true) && !(version is V1),
        Err(message) => if value != Some(true) { message@ == "E_INPUT_BLOB: absent must be true"@ }
            else { version is V1 && message@ == "E_INPUT_SNAPSHOT: absence requires snapshot v2"@ },
    },
{
    if !matches!(value, Some(true)) { return Err("E_INPUT_BLOB: absent must be true"); }
    match version {
        Version::V1 => Err("E_INPUT_SNAPSHOT: absence requires snapshot v2"),
        _ => Ok(()),
    }
}

pub fn is_byte(value: Option<u64>) -> (accepted: bool)
    ensures accepted == (value matches Some(n) && n <= 255),
{
    match value { Some(n) => n <= 255, None => false }
}

/// Check the original JSON slice without allocating a second byte array.
pub fn first_bad_byte<T, F: Fn(&T) -> bool>(bytes: &[T], valid: F) -> (bad: Option<usize>)
    requires forall|v: &T| valid.requires((v,)),
    ensures match bad {
        None => forall|i: int| 0 <= i < bytes.len() ==> #[trigger] valid.ensures((&bytes@[i],), true),
        Some(i) => i < bytes.len() && valid.ensures((&bytes@[i as int],), false)
            && forall|j: int| 0 <= j < i ==> #[trigger] valid.ensures((&bytes@[j],), true),
    },
{
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|v: &T| valid.requires((v,)),
            forall|j: int| 0 <= j < i ==> #[trigger] valid.ensures((&bytes@[j],), true),
        decreases bytes.len() - i,
    {
        if !valid(&bytes[i]) { return Some(i); }
        i += 1;
    }
    None
}

pub fn admit_bytes(bad: Option<Option<usize>>) -> (out: Result<(), String>)
    ensures out.is_ok() == (bad == Some(Option::<usize>::None)),
        out matches Err(e) ==> e@ == "E_INPUT_BLOB: invalid retained byte array"@,
{
    match bad {
        Some(None) => Ok(()),
        _ => Err("E_INPUT_BLOB: invalid retained byte array".to_string()),
    }
}

pub fn validate_alias<T, S, K>(system: Option<T>, sdk: Option<T>, check_system: S, check_sdk: K)
    -> (out: Result<(), String>)
    where S: FnOnce(T) -> Result<(), String>, K: FnOnce(T) -> Result<(), String>
    requires forall|v: T| check_system.requires((v,)), forall|v: T| check_sdk.requires((v,)),
    ensures match (system, sdk) {
        (None, None) => out.is_ok(),
        (Some(v), None) => check_system.ensures((v,), out),
        (None, Some(v)) => check_sdk.ensures((v,), out),
        (Some(_), Some(_)) => out matches Err(e) && e@ == "E_INPUT_BLOB: conflicting alias origins"@,
    },
{
    match (system, sdk) {
        (None, None) => Ok(()),
        (Some(v), None) => check_system(v),
        (None, Some(v)) => check_sdk(v),
        (Some(_), Some(_)) => Err("E_INPUT_BLOB: conflicting alias origins".to_string()),
    }
}

pub fn admit_reference(path_ok: bool, digest_ok: bool, length_ok: bool) -> (out: Result<(), &'static str>)
    ensures match out {
        Ok(()) => path_ok && digest_ok && length_ok,
        Err(message) => if !path_ok { message@ == "E_INPUT_BLOB: reference must be within host state"@ }
            else if !digest_ok { message@ == "E_INPUT_BLOB: invalid digest"@ }
            else { !length_ok && message@ == "E_INPUT_BLOB: invalid length"@ },
    },
{
    if !path_ok { return Err("E_INPUT_BLOB: reference must be within host state"); }
    if !digest_ok { return Err("E_INPUT_BLOB: invalid digest"); }
    if !length_ok { return Err("E_INPUT_BLOB: invalid length"); }
    Ok(())
}
}
