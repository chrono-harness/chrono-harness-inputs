//! Registration proposes installed paths. Capture admits them against its fixed documents.
use std::collections::btree_map::Iter;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {
pub open spec fn identifier_byte(b: u8) -> bool {
    48 <= b <= 57 || 65 <= b <= 90 || 97 <= b <= 122 || b == 46 || b == 45 || b == 95
}

pub fn identifier(name: &[u8]) -> (valid: bool)
    ensures valid == (name.len() > 0 && !(name.len() == 1 && name@[0] == 46)
        && !(name.len() == 2 && name@[0] == 46 && name@[1] == 46)
        && forall|i: int| 0 <= i < name.len() ==> identifier_byte(#[trigger] name@[i])),
{
    if name.len() == 0 || (name.len() == 1 && name[0] == 46)
        || (name.len() == 2 && name[0] == 46 && name[1] == 46) { return false; }
    let mut i = 0;
    while i < name.len()
        invariant i <= name.len(),
            forall|j: int| 0 <= j < i ==> identifier_byte(#[trigger] name@[j]),
        decreases name.len() - i,
    {
        let b = name[i];
        if !(48 <= b && b <= 57 || 65 <= b && b <= 90 || 97 <= b && b <= 122
            || b == 46 || b == 45 || b == 95) { return false; }
        i += 1;
    }
    true
}

pub fn anchored_program(declared: bool, anchored: bool, version4: bool, member: bool)
    -> (allowed: bool)
    ensures allowed == (declared && (!anchored || (version4 && member))),
{
    declared && (!anchored || (version4 && member))
}

pub fn xcode_mapping(platform: bool, schema: bool, selected: bool, xcrun: bool, conflicting: bool,
    present: bool, digest: bool, absolute: bool, name: Option<&str>, suffix: bool)
    -> (allowed: bool)
    ensures allowed == (platform && schema && selected && xcrun && !conflicting
        && present && digest && absolute && suffix && (name matches Some(s) &&
            (s@ == "clang"@ || s@ == "ld"@))),
{
    let Some(name) = name else { return false; };
    platform && schema && selected && xcrun && !conflicting && present && digest && absolute
        && suffix && (name == "clang" || name == "ld")
}

pub fn sysroot_mapping(version: Option<u64>, selected: bool, present: bool, conflicting: bool,
    fields: Option<usize>, toolchain: bool, target: bool, tool: bool, length: bool, digest: bool,
    absolute: bool, member: bool) -> (allowed: bool)
    ensures allowed == (selected && present && !conflicting && target && tool && absolute && member
        && ((version == Some(4u64) && fields == Some(3usize) && toolchain && length && digest)
        || (version == Some(5u64) && fields == Some(2usize) && !toolchain && !length && !digest))),
{
    selected && present && !conflicting && target && tool && absolute && member &&
        match version {
            Some(4) => matches!(fields, Some(3)) && toolchain && length && digest,
            Some(5) => matches!(fields, Some(2)) && !toolchain && !length && !digest,
            _ => false,
        }
}

pub fn alias_mapping(schema: bool, present: bool, conflicting: bool, installed: bool,
    digest: bool, same_hash: bool, declaration: bool, system: Option<(bool, bool)>) -> (ok: bool)
    ensures ok == (schema && present && !conflicting && !installed && digest && same_hash && declaration
        && (system.is_none() || system == Some((false, true)))),
{
    schema && present && !conflicting && !installed && digest && same_hash && declaration &&
        match system { None => true, Some((sdk, length)) => !sdk && length }
}

pub fn mapping_origin(xcode: bool, sysroot: bool, tool: bool) -> (origin: Option<&'static str>)
    ensures match origin {
        None => !xcode && !sysroot && !tool,
        Some(s) => if xcode { s@ == "Xcode tool"@ } else if sysroot { s@ == "sysroot"@ }
            else { tool && s@ == "installed tool"@ },
    },
{
    if xcode { Some("Xcode tool") } else if sysroot { Some("sysroot") }
    else if tool { Some("installed tool") } else { None }
}

pub fn same_endpoint(config_matches: bool, selection_matches: bool) -> (accepted: bool)
    ensures accepted == (config_matches && selection_matches),
{
    config_matches && selection_matches
}

pub fn require_projection(ids: bool, schema: Result<bool, &'static str>) -> (out: Result<(), String>)
    ensures if !ids { out matches Err(e) && e@ == "E_INPUT_SCOPE: capture plan differs from the projected input IDs"@ }
        else { match schema {
            Err(message) => out matches Err(e) && e@ == message@,
            Ok(false) => out matches Err(e) && e@ == "E_INPUT_SNAPSHOT: capture plan has the wrong snapshot schema"@,
            Ok(true) => out.is_ok(),
        } },
{
    if !ids { return Err("E_INPUT_SCOPE: capture plan differs from the projected input IDs".to_string()); }
    match schema {
        Err(e) => Err(e.to_string()),
        Ok(false) => Err("E_INPUT_SNAPSHOT: capture plan has the wrong snapshot schema".to_string()),
        Ok(true) => Ok(()),
    }
}

/// Registration fixes the endpoint before any narrower projection is admitted.
pub fn check_scope(config: bool, selection: bool,
    projection: Option<(bool, Result<bool, &'static str>)>) -> (out: Result<(), String>)
    ensures if !config || !selection {
        out matches Err(e) && e@ == "E_INPUT_SNAPSHOT: capture plan differs from the fixed configuration selection"@
    } else {
        match projection {
            None => out.is_ok(),
            Some((false, _)) => out matches Err(e) && e@ == "E_INPUT_SCOPE: capture plan differs from the projected input IDs"@,
            Some((true, Err(e))) => out matches Err(message) && message@ == e@,
            Some((true, Ok(false))) => out matches Err(e) && e@ == "E_INPUT_SNAPSHOT: capture plan has the wrong snapshot schema"@,
            Some((true, Ok(true))) => out.is_ok(),
        }
    },
{
    if !same_endpoint(config, selection) {
        return Err("E_INPUT_SNAPSHOT: capture plan differs from the fixed configuration selection".to_string());
    }
    match projection {
        Some((ids, schema)) => require_projection(ids, schema),
        None => Ok(()),
    }
}

/// SDK admission binds the location in the plan consumed by system alias checks.
pub fn checked_mappings<T, I: FnOnce(&T) -> Result<(), String>,
    S: FnOnce(T) -> Result<T, String>, Y: FnOnce(&T) -> Result<(), String>>(
    scope: Result<(), String>, plan: T, installed: I, sdk: S, system: Y,
) -> (out: Result<T, String>)
    requires installed.requires((&plan,)), sdk.requires((plan,)),
        forall|bound: &T| system.requires((bound,)),
    ensures match scope {
        Err(e) => out == Err(e),
        Ok(()) => match out {
            Ok(bound) => installed.ensures((&plan,), Ok(()))
                && sdk.ensures((plan,), Ok(bound)) && system.ensures((&bound,), Ok(())),
            Err(e) => installed.ensures((&plan,), Err(e))
                || (installed.ensures((&plan,), Ok(())) && (
                    sdk.ensures((plan,), Err(e))
                    || exists|bound: T| #[trigger] sdk.ensures((plan,), Ok(bound))
                        && system.ensures((&bound,), Err(e)))),
        },
    },
{
    scope?;
    installed(&plan)?;
    let bound = sdk(plan)?;
    system(&bound)?;
    Ok(bound)
}

pub fn declared_identity(version: Option<u64>, hash: bool, length: bool) -> (valid: bool)
    ensures valid == (version != Some(5u64) || (!hash && !length)),
{
    !matches!(version, Some(5)) || !(hash || length)
}

pub fn missing_member(required: bool, mapped: bool, xcode: bool, sysroot: bool, tool: bool)
    -> (missing: Option<&'static str>)
    ensures match missing {
        None => !required || mapped || (!xcode && !sysroot && !tool),
        Some(name) => required && !mapped && (if xcode { name@ == "Xcode tool"@ }
            else if sysroot { name@ == "sysroot"@ } else { tool && name@ == "installed tool"@ }),
    },
{
    if required && !mapped { mapping_origin(xcode, sysroot, tool) } else { None }
}

pub fn required_alias<'a, D>(id: Option<&'a str>, declaration: Option<&'a D>, required: bool)
    -> (row: Option<(&'a str, &'a D)>)
    ensures match row {
        None => !required || id.is_none() || declaration.is_none(),
        Some((name, value)) => required && id == Some(name) && declaration == Some(value),
    },
{
    match (id, declaration) {
        (Some(name), Some(value)) if required => Some((name, value)),
        _ => None,
    }
}

pub fn capture_operation(baseline: bool) -> (name: &'static str)
    ensures name@ == if baseline { "baseline-capture-plan-v1"@ } else { "capture-plan-v1"@ },
{
    if baseline { "baseline-capture-plan-v1" } else { "capture-plan-v1" }
}

pub fn inherit_tools(sdk: bool, sysroot: bool, xcode: bool) -> (inherit: bool)
    ensures inherit == (sdk || sysroot || xcode),
{
    sdk || sysroot || xcode
}

pub open spec fn single_member(name: Seq<u8>) -> bool {
    name.len() > 0
        && !(name.len() == 1 && name[0] == 46)
        && !(name.len() == 2 && name[0] == 46 && name[1] == 46)
        && forall|i: int| 0 <= i < name.len() ==> name[i] != 47
}

pub fn permitted(required: bool, absolute: bool, present: bool, member: Option<&[u8]>,
    digest: bool, registered: bool) -> (accepted: bool)
    ensures accepted == (required && absolute && present && digest && registered
        && (member matches Some(name) && single_member(name@))),
{
    if !required || !absolute || !present || !digest || !registered { return false; }
    let Some(name) = member else { return false; };
    if name.is_empty() || (name.len() == 1 && name[0] == 46u8)
        || (name.len() == 2 && name[0] == 46u8 && name[1] == 46u8) { return false; }
    let mut i = 0;
    while i < name.len()
        invariant member == Some(name), required && absolute && present && digest && registered,
            name.len() > 0, !(name.len() == 1 && name@[0] == 46),
            !(name.len() == 2 && name@[0] == 46 && name@[1] == 46),
            i <= name.len(), forall|j: int| 0 <= j < i ==> name@[j] != 47,
        decreases name.len() - i,
    {
        if name[i] == 47u8 { assert(!single_member(name@)); return false; }
        i += 1;
    }
    true
}

/// Use the original BTreeMap iterator and stop before observing any later mapping.
pub fn first_invalid<'a, K: 'a, V: 'a, F: Fn(&K, &V) -> bool>(
    mappings: Iter<'a,K,V>, accept: F,
) -> (bad: Option<&'a K>)
    requires forall|key: &K, value: &V| accept.requires((key, value)),
    ensures match bad {
        Some(key) => exists|i: int| 0 <= i < mappings.remaining().len()
            && mappings.remaining()[i].0 == key
            && #[trigger] accept.ensures(mappings.remaining()[i], false)
            && forall|j: int| 0 <= j < i ==>
                #[trigger] accept.ensures(mappings.remaining()[j], true),
        None => forall|i: int| 0 <= i < mappings.remaining().len() ==>
            #[trigger] accept.ensures(mappings.remaining()[i], true),
    },
{
    let ghost rows = mappings.remaining();
    let mut iter = mappings;
    let ghost mut position: int = 0;
    loop
        invariant rows == mappings.remaining(), 0 <= position <= rows.len(),
            forall|key: &K, value: &V| accept.requires((key, value)),
            iter.remaining() == rows.skip(position),
            forall|i: int| 0 <= i < position ==> #[trigger] accept.ensures(rows[i], true),
        decreases rows.len() - position,
    {
        let Some((key, value)) = iter.next() else { return None; };
        assert((key, value) == rows[position]);
        if !accept(key, value) {
            assert(accept.ensures(rows[position], false));
            return Some(key);
        }
        proof {
            position = position + 1;
            assert(iter.remaining() =~= rows.skip(position));
        }
    }
}
}
