//! On-disk file identities and relative addresses used by input snapshots.
#[cfg(verus_keep_ghost)]
use super::retained_shape::identity;
use super::retained_shape::{IdentityKind, valid_identity};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn full_oid(s: &[u8]) -> (out: Result<(), String>)
    ensures out.is_ok() == identity(s@, IdentityKind::Commit),
        out matches Err(e) ==> e@ == "expected full nonzero lowercase commit OID"@,
{
    if valid_identity(s, IdentityKind::Commit) { Ok(()) }
    else { Err("expected full nonzero lowercase commit OID".to_string()) }
}

#[derive(Clone, Copy)]
pub enum PathKind { Relative, Normal, Member, SystemTarget, SdkTarget }

// The caller strips the leading slash for absolute paths. A system symlink,
// unlike an input address, can legitimately point to a parent directory.
pub open spec fn permitted_at(s: Seq<u8>, i: int, kind: PathKind) -> bool {
    let start = i == 0 || s[i - 1] == 47;
    let dot = s[i] == 46 && (i + 1 == s.len() || s[i + 1] == 47);
    let parent = s[i] == 46 && i + 1 < s.len() && s[i + 1] == 46
        && (i + 2 == s.len() || s[i + 2] == 47);
    let git = s[i] == 46 && i + 3 < s.len() && (s[i + 1] == 103 || s[i + 1] == 71)
        && (s[i + 2] == 105 || s[i + 2] == 73) && (s[i + 3] == 116 || s[i + 3] == 84)
        && (i + 4 == s.len() || s[i + 4] == 47);
    s[i] != 0 && s[i] != 10 && s[i] != 13 && s[i] != 92
        && (!(kind is SdkTarget) || s[i] != 47)
        && (kind is Relative || s[i] != 47 || i + 1 < s.len())
        && (!start || (
            ((kind is Relative && i > 0) || (s[i] != 47 && !dot))
            && (kind is SystemTarget || !parent)
            && (!(kind is Member) || !git)))
}

pub open spec fn valid_path(s: Seq<u8>, kind: PathKind) -> bool {
    s.len() > 0 && forall|i: int| 0 <= i < s.len() ==> #[trigger] permitted_at(s, i, kind)
}

fn valid_position(s: &[u8], i: usize, kind: PathKind) -> (ok: bool)
    requires i < s.len(),
    ensures ok == permitted_at(s@, i as int, kind),
{
    let b = s[i];
    if b == 0 || b == 10 || b == 13 || b == 92 { return false; }
    let remaining = s.len() - i;
    if b == b'/' && (matches!(kind, PathKind::SdkTarget)
        || (!matches!(kind, PathKind::Relative) && remaining == 1)) { return false; }
    if i > 0 && s[i - 1] != b'/' { return true; }
    if b == b'/' { return i > 0 && matches!(kind, PathKind::Relative); }
    if b != b'.' { return true; }
    if remaining == 1 || s[i + 1] == b'/' {
        return i > 0 && matches!(kind, PathKind::Relative);
    }
    if s[i + 1] == b'.' && (remaining == 2 || s[i + 2] == b'/') {
        let allow_parent = matches!(kind, PathKind::SystemTarget);
        return allow_parent;
    }
    !(matches!(kind, PathKind::Member) && remaining >= 4
        && (s[i + 1] == b'g' || s[i + 1] == b'G')
        && (s[i + 2] == b'i' || s[i + 2] == b'I')
        && (s[i + 3] == b't' || s[i + 3] == b'T')
        && (remaining == 4 || s[i + 4] == b'/'))
}

pub fn path_allowed(s: &[u8], kind: PathKind) -> (ok: bool)
    ensures ok == valid_path(s@, kind),
{
    if s.len() == 0 { return false; }
    let mut i = 0;
    while i < s.len()
        invariant 0 < s.len(), i <= s.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] permitted_at(s@, j, kind),
        decreases s.len() - i,
    {
        if !valid_position(s, i, kind) { assert(!valid_path(s@, kind)); return false; }
        i += 1;
    }
    true
}

pub open spec fn below(s: Seq<u8>, prefix: Seq<u8>) -> bool {
    s.len() > prefix.len() && (forall|j: int| 0 <= j < prefix.len() ==> #[trigger] s[j] == prefix[j])
        && valid_path(s, PathKind::Relative)
}

pub fn state_address(s: &[u8], prefix: &[u8]) -> (ok: bool)
    ensures ok == below(s@, prefix@),
{
    if s.len() <= prefix.len() { return false; }
    let mut i = 0usize;
    while i < prefix.len()
        invariant s.len() > prefix.len(), i <= prefix.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] s@[j] == prefix@[j],
        decreases prefix.len() - i,
    {
        if s[i] != prefix[i] { assert(!below(s@, prefix@)); return false; }
        i += 1;
    }
    path_allowed(s, PathKind::Relative)
}

pub fn absolute_components(tail: Option<&[u8]>) -> (ok: bool)
    ensures ok == (tail matches Some(s) && valid_path(s@, PathKind::Normal)),
{
    match tail { Some(s) => path_allowed(s, PathKind::Normal), None => false }
}

pub(crate) fn copied_length(previous: u64, count: u64) -> (total: Option<u64>)
    ensures match total {
        Some(size) => size as int == previous as int + count as int,
        None => previous as int + count as int > u64::MAX,
    },
{
    previous.checked_add(count)
}

#[verifier::prophetic]
pub open spec fn copied_step<S, R, W>(a: (S, u64), b: (S, u64), read: R, write: W) -> bool
    where R: Fn(S) -> Result<(S, u64), String>, W: Fn(S, u64) -> Result<S, String>
{
    exists|s: S, n: u64| n > 0 && a.1 + n == b.1 &&
        #[trigger] read.ensures((a.0,), Ok::<(S, u64), String>((s, n))) &&
        write.ensures((s, n), Ok::<S, String>(b.0))
}

#[verifier::prophetic]
pub open spec fn copied_prefix<S, R, W>(start: S, states: Seq<(S, u64)>, read: R, write: W) -> bool
    where R: Fn(S) -> Result<(S, u64), String>, W: Fn(S, u64) -> Result<S, String>
{
    states.len() > 0 && states[0] == (start, 0u64) &&
    forall|j: int| 0 <= j < states.len() - 1 ==>
        #[trigger] copied_step(states[j], states[j + 1], read, write)
}

pub(crate) fn copy_blocks<S, R, W>(start: S, read: R, write: W) -> (out: Result<(S, u64), String>)
    where R: Fn(S) -> Result<(S, u64), String>, W: Fn(S, u64) -> Result<S, String>
    requires forall|s: S| read.requires((s,)),
        forall|s: S, n: u64| n > 0 ==> write.requires((s, n)),
    ensures exists|states: Seq<(S, u64)>| #[trigger] copied_prefix(start, states, read, write) && {
        let last = states.last();
        match out {
            Ok((done, size)) => size == last.1 && read.ensures((last.0,), Ok::<(S, u64), String>((done, 0))),
            Err(e) => read.ensures((last.0,), Err::<(S, u64), String>(e)) ||
                exists|filled: S, count: u64| count > 0 &&
                    #[trigger] read.ensures((last.0,), Ok::<(S, u64), String>((filled, count))) &&
                    (write.ensures((filled, count), Err::<S, String>(e)) ||
                        (last.1 + count > u64::MAX && e@ == "file length overflow"@)),
        }
    },
{
    let ghost states = seq![(start, 0u64)];
    let mut cursor = start;
    let mut length = 0u64;
    loop
        invariant copied_prefix(start, states, read, write), states.last() == (cursor, length),
            forall|s: S| read.requires((s,)),
            forall|s: S, n: u64| n > 0 ==> write.requires((s, n)),
        decreases u64::MAX - length,
    {
        let (filled, count) = read(cursor)?;
        assert(read.ensures((states.last().0,), Ok::<(S, u64), String>((filled, count))));
        if count == 0 { return Ok((filled, length)); }
        cursor = write(filled, count)?;
        assert(write.ensures((filled, count), Ok::<S, String>(cursor)));
        let Some(size) = copied_length(length, count) else { return Err("file length overflow".to_string()); };
        proof {
            let old_states = states;
            states = states.push((cursor, size));
            assert(copied_step(old_states.last(), (cursor, size), read, write));
            assert forall|j: int| 0 <= j < states.len() - 1 implies
                #[trigger] copied_step(states[j], states[j + 1], read, write) by {
                if j < old_states.len() - 1 {
                    assert(copied_step(old_states[j], old_states[j + 1], read, write));
                }
            }
            assert(copied_prefix(start, states, read, write));
        }
        length = size;
    }
}

/// A zero-length input needs no allocation. Both supported hosts use signed offsets.
pub(crate) fn reservation_size(length: u64) -> (size: Result<Option<i64>, &'static str>)
    ensures match size {
        Ok(None) => length == 0,
        Ok(Some(n)) => 0 < n && n as int == length as int,
        Err(error) => length > i64::MAX as u64
            && error@ == "cannot reserve input beyond filesystem offset range"@,
    },
{
    if length == 0 { Ok(None) }
    else if length > i64::MAX as u64 { Err("cannot reserve input beyond filesystem offset range") }
    else { Ok(Some(length as i64)) }
}

pub enum FileObservation<E> {
    Read,
    Absent,
    NonRegular,
    Failed(E),
}

pub(crate) fn admit_component<F: FnOnce() -> String>(normal: bool, invalid: F) -> (out: Result<(), String>)
    requires !normal ==> invalid.requires(()),
    ensures out.is_ok() == normal, out matches Err(e) ==> invalid.ensures((), e),
{
    if normal { Ok(()) } else { Err(invalid()) }
}

pub(crate) fn valid_chain<T, F: Fn(&T) -> bool>(links: &[T], system: bool, valid: F) -> (ok: bool)
    requires forall|link: &T| valid.requires((link,)),
    ensures if ok {
        links.len() > 0 && (!system || links.len() <= 40)
        && forall|j: int| 0 <= j < links.len() ==> #[trigger] valid.ensures((&links@[j],), true)
    } else {
        links.len() == 0 || (system && links.len() > 40)
        || exists|i: int| 0 <= i < links.len() && #[trigger] valid.ensures((&links@[i],), false)
    },
{
    if links.len() == 0 || (system && links.len() > 40) { return false; }
    let mut i = 0usize;
    while i < links.len()
        invariant links.len() > 0, !system || links.len() <= 40, i <= links.len(),
            forall|link: &T| valid.requires((link,)),
            forall|j: int| 0 <= j < i ==> #[trigger] valid.ensures((&links@[j],), true),
        decreases links.len() - i,
    {
        if !valid(&links[i]) {
            assert(valid.ensures((&links@[i as int],), false));
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn alias_platform(selected: Option<&str>, declared: &str, system: bool) -> (ok: bool)
    ensures ok == ((selected matches Some(s) && s@ == declared@)
        && if system { declared@ == "linux-x86_64"@ }
            else { declared@ == "macos-aarch64"@ || declared@ == "macos-x86_64"@ }),
{
    let Some(selected) = selected else { return false; };
    selected == declared && if system { declared == "linux-x86_64" }
        else { declared == "macos-aarch64" || declared == "macos-x86_64" }
}

pub(crate) fn alias_shape(platform_ok: bool, resolved: bool, sdk: Option<(bool, bool)>, chain: bool)
    -> (ok: bool)
    ensures ok == (platform_ok && resolved && chain && (sdk.is_none() || sdk == Some((true, true)))),
{
    platform_ok && resolved && chain && match sdk {
        None => true,
        Some((normal, suffix)) => normal && suffix,
    }
}

pub(crate) fn sdk_descendant(normal: bool, prefix: bool, root: bool) -> (ok: bool)
    ensures ok == (normal && prefix && !root),
{
    normal && prefix && !root
}

pub(crate) fn sdk_declaration<T, F: Fn(&T, &T) -> (bool, bool)>(
    fixed: bool, identical: bool, descendant: bool, portable: (bool, bool, bool),
    actual: &[T], expected: &[T], compare: F,
) -> (ok: bool)
    requires forall|a: &T, b: &T| compare.requires((a, b)),
    ensures if fixed { ok == (identical && descendant) }
        else if !descendant || portable != (true, true, true) || actual.len() != expected.len() { !ok }
        else if ok { forall|j: int| 0 <= j < actual.len() ==>
            #[trigger] compare.ensures((&actual@[j], &expected@[j]), (true, true)) }
        else { exists|j: int, facts: (bool, bool)| 0 <= j < actual.len()
            && facts != (true, true) && #[trigger] compare.ensures((&actual@[j], &expected@[j]), facts) },
{
    if fixed { return identical && descendant; }
    if !descendant || !portable.0 || !portable.1 || !portable.2
        || actual.len() != expected.len() { return false; }
    let mut i = 0;
    while i < actual.len()
        invariant !fixed, descendant, portable == (true, true, true),
            i <= actual.len(), actual.len() == expected.len(),
            forall|a: &T, b: &T| compare.requires((a, b)),
            forall|j: int| 0 <= j < i ==>
                #[trigger] compare.ensures((&actual@[j], &expected@[j]), (true, true)),
        decreases actual.len() - i,
    {
        let facts = compare(&actual[i], &expected[i]);
        if !facts.0 || !facts.1 {
            assert(compare.ensures((&actual@[i as int], &expected@[i as int]), facts));
            assert(exists|j: int, p: (bool, bool)| 0 <= j < actual.len()
                && p != (true, true) && #[trigger] compare.ensures((&actual@[j], &expected@[j]), p));
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn sdk_hops(components: usize, links: usize) -> (n: Result<usize, &'static str>)
    ensures match n {
        Ok(count) => count as int == components as int + links as int,
        Err(e) => components as int + links as int > usize::MAX && e@ == "SDK path too long"@,
    },
{
    match components.checked_add(links) {
        Some(n) => Ok(n),
        None => Err("SDK path too long"),
    }
}

// A declared hop consumes one link. A regular component advances the path.
pub(crate) fn sdk_hop(terminal: bool, symlink: bool, declared: bool, root: bool, file: bool, dir: bool)
    -> (out: Result<bool, &'static str>)
    ensures match out {
        Ok(true) => symlink && declared && (terminal || root),
        Ok(false) => !symlink && !declared && (if terminal { file } else { dir }),
        Err(e) => if symlink {
            (!declared || (!terminal && !root)) && e@ == "undeclared SDK symlink"@
        } else if declared { e@ == "declared SDK alias is no longer a symlink"@ }
        else if terminal { !file && e@ == "SDK input is not a regular file"@ }
        else { !dir && e@ == "SDK path component is not a directory"@ },
    },
{
    if symlink {
        if declared && (terminal || root) { Ok(true) } else { Err("undeclared SDK symlink") }
    } else if declared { Err("declared SDK alias is no longer a symlink") }
    else if terminal && !file { Err("SDK input is not a regular file") }
    else if !terminal && !dir { Err("SDK path component is not a directory") }
    else { Ok(false) }
}

pub(crate) fn sdk_target<F: FnOnce() -> String>(terminal: bool, same: bool, sibling: bool, mismatch: F)
    -> (out: Result<bool, String>)
    requires !same ==> mismatch.requires(()),
    ensures match out {
        Ok(replace_root) => same && (terminal || sibling) && replace_root == !terminal,
        Err(e) => if same { !terminal && !sibling && e@ == "SDK directory alias must name a sibling SDK"@ }
            else { mismatch.ensures((), e) },
    },
{
    if !same { Err(mismatch()) }
    else if !terminal && !sibling { Err("SDK directory alias must name a sibling SDK".to_string()) }
    else { Ok(!terminal) }
}

pub(crate) fn sdk_component<S, F: FnOnce(S) -> Result<S, String>>(
    state: S, advance: bool, next: F,
) -> (out: Result<S, String>)
    requires advance ==> next.requires((state,)),
    ensures if advance { next.ensures((state,), out) } else { out == Ok::<S, String>(state) },
{
    if advance { next(state) } else { Ok(state) }
}

pub(crate) fn sdk_advance<S, F: FnOnce(S) -> Result<S, String>>(
    state: S, follow: bool, redirect: F,
) -> (out: Result<(S, bool), String>)
    requires follow ==> redirect.requires((state,)),
    ensures if !follow { out == Ok::<(S, bool), String>((state, true)) }
        else { match out {
            Ok((next, advance)) => !advance && redirect.ensures((state,), Ok::<S, String>(next)),
            Err(e) => redirect.ensures((state,), Err::<S, String>(e)),
        } },
{
    if follow { Ok((redirect(state)?, false)) } else { Ok((state, true)) }
}

pub(crate) fn inspect_prefix<E, S: FnOnce() -> String, F: FnOnce(E) -> String>(
    symlink: Result<bool, (bool, E)>, linked: S, failed: F,
) -> (out: Result<(), String>)
    requires symlink == Ok::<bool, (bool, E)>(true) ==> linked.requires(()),
        symlink matches Err((false, e)) ==> failed.requires((e,)),
    ensures match symlink {
        Ok(true) => out matches Err(msg) && linked.ensures((), msg),
        Ok(false) | Err((true, _)) => out.is_ok(),
        Err((false, e)) => out matches Err(msg) && failed.ensures((e,), msg),
    },
{
    match symlink {
        Ok(true) => Err(linked()),
        Ok(false) | Err((true, _)) => Ok(()),
        Err((false, e)) => Err(failed(e)),
    }
}

pub(crate) fn read_observed<T, E, R, N, F>(
    action: FileObservation<E>, read: R, nonregular: N, failed: F,
) -> (out: Result<Option<T>, String>)
    where R: FnOnce() -> Result<T, String>, N: FnOnce() -> String, F: FnOnce(E) -> String
    requires action is Read ==> read.requires(()), action is NonRegular ==> nonregular.requires(()),
        action matches FileObservation::Failed(e) ==> failed.requires((e,)),
    ensures match action {
        FileObservation::Read => match out {
            Ok(Some(t)) => read.ensures((), Ok::<T, String>(t)),
            Err(e) => read.ensures((), Err::<T, String>(e)),
            Ok(None) => false,
        },
        FileObservation::Absent => out == Ok::<Option<T>, String>(None),
        FileObservation::NonRegular => out matches Err(msg) && nonregular.ensures((), msg),
        FileObservation::Failed(e) => out matches Err(msg) && failed.ensures((e,), msg),
    },
{
    match action {
        FileObservation::Read => Ok(Some(read()?)),
        FileObservation::Absent => Ok(None),
        FileObservation::NonRegular => Err(nonregular()),
        FileObservation::Failed(e) => Err(failed(e)),
    }
}

pub(crate) fn reserve_if_needed<F: FnOnce(i64) -> Result<(), String>>(length: u64, reserve: F)
    -> (out: Result<(), String>)
    requires 0 < length <= i64::MAX ==> reserve.requires((length as i64,)),
    ensures if length == 0 { out.is_ok() }
        else if length > i64::MAX { out matches Err(e) && e@ == "cannot reserve input beyond filesystem offset range"@ }
        else { reserve.ensures((length as i64,), out) },
{
    match reservation_size(length) {
        Err(message) => Err(message.to_string()),
        Ok(None) => Ok(()),
        Ok(Some(size)) => reserve(size),
    }
}

/// Read errno only when the clone or attribute operation reports failure.
pub(crate) fn clone_status<E, F: FnOnce() -> E>(code: i32, failure: F)
    -> (out: Result<(), E>)
    requires code != 0 ==> failure.requires(()),
    ensures if code == 0 { out == Ok::<(), E>(()) }
        else { out matches Err(e) && failure.ensures((), e) },
{
    if code == 0 { Ok(()) } else { Err(failure()) }
}

pub(crate) fn clone_fallback(code: Option<i32>, unsupported: &[i32], linux: bool, invalid: i32)
    -> (ok: bool)
    ensures ok == (code matches Some(n) && ((linux && n == invalid)
        || exists|i: int| 0 <= i < unsupported.len() && #[trigger] unsupported@[i] == n)),
{
    let Some(n) = code else { return false; };
    if linux && n == invalid { return true; }
    let mut i = 0;
    while i < unsupported.len()
        invariant code == Some(n), !linux || n != invalid, i <= unsupported.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] unsupported@[j] != n,
        decreases unsupported.len() - i,
    {
        if unsupported[i] == n { return true; }
        i += 1;
    }
    false
}

pub(crate) fn clone_result<D, T, E>(directory: D, cloned: Result<T, (bool, E)>)
    -> (out: Result<Option<(D, T)>, E>)
    ensures out == match cloned {
        Ok(file) => Ok::<Option<(D,T)>, E>(Some((directory, file))),
        Err((true, _)) => Ok::<Option<(D,T)>, E>(None),
        Err((false, error)) => Err::<Option<(D,T)>, E>(error),
    },
{
    match cloned {
        Ok(file) => Ok(Some((directory, file))),
        Err((true, _)) => Ok(None),
        Err((false, error)) => Err(error),
    }
}

pub(crate) fn attribute_count<E, F: FnOnce() -> E>(reported: isize, failed: F)
    -> (out: Result<usize, E>)
    requires reported < 0 ==> failed.requires(()),
    ensures match out {
        Ok(n) => n as int == reported as int,
        Err(e) => reported < 0 && failed.ensures((), e),
    },
{
    if reported < 0 { Err(failed()) } else { Ok(reported as usize) }
}

pub(crate) fn clear_attributes<E, F: FnOnce(usize) -> Result<(), E>>(size: usize, clear: F)
    -> (out: Result<(), E>)
    requires size > 0 ==> clear.requires((size,)),
    ensures if size == 0 { out.is_ok() } else { clear.ensures((size,), out) },
{
    if size == 0 { Ok(()) } else { clear(size) }
}

/// The OS reports whether the entry is regular and whether an error is NotFound.
pub fn classify_file_observation<E>(metadata: Result<bool, (bool, E)>) -> (action: FileObservation<E>)
    ensures action == match metadata {
        Ok(true) => FileObservation::<E>::Read,
        Ok(false) => FileObservation::<E>::NonRegular,
        Err((true, _)) => FileObservation::<E>::Absent,
        Err((false, error)) => FileObservation::<E>::Failed(error),
    },
{
    match metadata {
        Ok(true) => FileObservation::Read,
        Ok(false) => FileObservation::NonRegular,
        Err((true, _)) => FileObservation::Absent,
        Err((false, error)) => FileObservation::Failed(error),
    }
}

spec fn hex_value(n: int) -> int {
    if n < 10 { 48 + n } else { 87 + n }
}

fn hex_char(n: u8) -> (ch: char)
    requires n < 16,
    ensures ch as int == (if n < 10 { 48 + n as int } else { 87 + n as int }),
{
    (if n < 10 { b'0' + n } else { b'a' + (n - 10) }) as char
}

fn digest_text(digest: [u8; 32]) -> (text: String)
    ensures text@.len() == 64,
        forall|j: int| 0 <= j < 32 ==>
            #[trigger] text@[2*j] as int == hex_value(digest@[j] as int / 16)
            && text@[2*j+1] as int == hex_value(digest@[j] as int % 16),
{
    let mut text = String::new();
    let mut i: usize = 0;
    while i < 32
        invariant i <= 32, text@.len() == 2 * i,
            forall|j: int| 0 <= j < i ==>
                #[trigger] text@[2*j] as int == hex_value(digest@[j] as int / 16)
                && text@[2*j+1] as int == hex_value(digest@[j] as int % 16),
        decreases 32 - i,
    {
        let ghost before = text@;
        text.push(hex_char(digest[i] / 16));
        text.push(hex_char(digest[i] % 16));
        assert forall|j: int| 0 <= j <= i implies
            #[trigger] text@[2*j] as int == hex_value(digest@[j] as int / 16)
            && text@[2*j+1] as int == hex_value(digest@[j] as int % 16) by {
            if j < i {
                assert(text@[2*j] == before[2*j]);
                assert(text@[2*j+1] == before[2*j+1]);
            }
        }
        i += 1;
    }
    text
}

fn sdk_rebase(current: bool, fixed: bool, nested: bool, sdk: bool) -> (choice: Option<bool>)
    ensures choice == (if !current || fixed { Some(false) }
        else if nested || !sdk { None } else { Some(true) }),
{
    if current && !fixed {
        if nested || !sdk { return None; }
        Some(true)
    } else {
        Some(false)
    }
}
}
#[cfg(not(verus_keep_ghost))]
use serde::Serialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
};

#[cfg(all(feature = "test-support", not(verus_keep_ghost)))]
use super::test_support::{NO_CLONE, RESERVE_ERROR};

// Reserve on the actual destination. An allocation owned by this file is
// visible to other writers on the volume without a process-local counter.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 21047b9c27baee1beb99f6082891489089af4a599500a1c91a0bc7d99383def7 Issue platform allocation calls at the verified signed size and translate native errors.
pub(crate) fn reserve_payload(file: &fs::File, length: u64) -> Result<(), String> {
    use std::os::fd::AsRawFd;
    reserve_if_needed(length, |size| {
        let failed = |e: std::io::Error| format!("reserve {length} bytes for local input: {e}");
        #[cfg(feature = "test-support")]
        if let Some(error) = RESERVE_ERROR.take() {
            return Err(failed(error));
        }
        #[cfg(target_os = "macos")]
        let result = {
            let mut request = libc::fstore_t {
                fst_flags: libc::F_ALLOCATEALL,
                fst_posmode: libc::F_PEOFPOSMODE,
                fst_offset: 0,
                fst_length: size,
                fst_bytesalloc: 0,
            };
            // SAFETY: the descriptor and the writable fstore live through fcntl.
            unsafe { libc::fcntl(file.as_raw_fd(), libc::F_PREALLOCATE, &mut request) }
        };
        #[cfg(target_os = "linux")]
        // SAFETY: this descriptor is open and the checked range starts at zero.
        let result =
            unsafe { libc::fallocate(file.as_raw_fd(), libc::FALLOC_FL_KEEP_SIZE, 0, size) };
        if result != 0 {
            return Err(failed(std::io::Error::last_os_error()));
        }
        Ok(())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2891e7c5fd195c67028de1f8bd7d50a3637090771b0d23e5f60b58c88d9d71bb Pass the platform errno constants and observed raw error to the verified fallback rule.
pub fn clone_unavailable(error: &std::io::Error) -> bool {
    clone_fallback(
        error.raw_os_error(),
        &[
            libc::EXDEV,
            libc::ENOTSUP,
            libc::ENOSYS,
            libc::ENOTTY,
            libc::EOPNOTSUPP,
        ],
        cfg!(target_os = "linux"),
        libc::EINVAL,
    )
}

#[cfg(all(not(verus_keep_ghost), target_os = "macos"))]
// verus-boundary 5f9d1eb456202c40a368ed581eac320cf0f47166bb3981dd1af862e88ba28125 Issue the Darwin clone, permission and xattr calls and feed the attribute cursor to verified traversal.
fn clone_macos(source: &fs::File, directory: &Path) -> std::io::Result<fs::File> {
    use std::os::{fd::AsRawFd, unix::fs::PermissionsExt};
    const CLONE_NOOWNERCOPY: u32 = 0x0002; // Darwin sys/clonefile.h
    let parent = fs::File::open(directory)?;
    // SAFETY: both descriptors are held open and the new name is a constant
    // relative to the private stage. Do not inherit ownership or the source ACL.
    let rc = unsafe {
        libc::fclonefileat(
            source.as_raw_fd(),
            parent.as_raw_fd(),
            c"bytes".as_ptr(),
            CLONE_NOOWNERCOPY,
        )
    };
    clone_status(rc, std::io::Error::last_os_error)?;
    let file = fs::File::open(directory.join("bytes"))?;
    file.set_permissions(fs::Permissions::from_mode(0o600))?;
    // clonefile also copies extended attributes. Snapshots contain only data.
    let fd = file.as_raw_fd();
    // SAFETY: a zero-sized request returns the required size.
    let size = unsafe { libc::flistxattr(fd, std::ptr::null_mut(), 0, 0) };
    let size = attribute_count(size, std::io::Error::last_os_error)?;
    clear_attributes(size, |size| {
        let mut attrs = vec![0u8; size];
        // SAFETY: the buffer is writable up to the length passed.
        let count = unsafe { libc::flistxattr(fd, attrs.as_mut_ptr().cast(), attrs.len(), 0) };
        let count = attribute_count(count, std::io::Error::last_os_error)?;
        let keys = attrs[..count].split_inclusive(|b| *b == 0);
        let _ = super::retained_shape::validate_entries(keys.clone(), keys.count(), |mut keys| {
            let key = keys
                .next()
                .ok_or_else(|| std::io::Error::other("missing attribute name"))?;
            let name = std::ffi::CStr::from_bytes_with_nul(key).map_err(std::io::Error::other)?;
            // SAFETY: name is NUL-terminated, and fd belongs to the clone only.
            let rc = unsafe { libc::fremovexattr(fd, name.as_ptr(), 0) };
            clone_status(rc, std::io::Error::last_os_error)?;
            Ok::<_, std::io::Error>(keys)
        })?;
        Ok::<(), std::io::Error>(())
    })?;
    Ok(file)
}

#[cfg(all(not(verus_keep_ghost), target_os = "linux"))]
// verus-boundary f61bdd074d55699d6574f0c355ecd41f51697e969819363cce267e4659504154 Open the private file and issue Linux FICLONE with the source descriptor.
fn clone_linux(source: &fs::File, directory: &Path) -> std::io::Result<fs::File> {
    use std::os::{fd::AsRawFd, unix::fs::OpenOptionsExt};
    let file = fs::OpenOptions::new()
        .create_new(true)
        .read(true)
        .write(true)
        .mode(0o600)
        .open(directory.join("bytes"))?;
    // SAFETY: FICLONE takes two open file descriptors, no pointer arguments.
    let rc = unsafe { libc::ioctl(file.as_raw_fd(), libc::FICLONE, source.as_raw_fd()) };
    clone_status(rc, std::io::Error::last_os_error)?;
    Ok(file)
}

#[cfg(all(not(verus_keep_ghost), any(target_os = "macos", target_os = "linux")))]
// verus-boundary 9aaa9bed88fbf224f4a2febe234749c67ffdcfe20fef788da6b990983e311d7c Create the private stage and supply the native clone result to the verified fallback decision.
pub(crate) fn clone_stage(
    source: &fs::File,
    directory: &Path,
) -> std::io::Result<Option<(tempfile::TempDir, fs::File)>> {
    use std::os::unix::fs::PermissionsExt;
    #[cfg(feature = "test-support")]
    if NO_CLONE.take() {
        return Ok(None);
    }
    fs::create_dir_all(directory)?;
    let dir = tempfile::Builder::new()
        .prefix("input-stage")
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir_in(directory)?;
    #[cfg(target_os = "macos")]
    let cloned = clone_macos(source, dir.path());
    #[cfg(target_os = "linux")]
    let cloned = clone_linux(source, dir.path());
    clone_result(dir, cloned.map_err(|e| (clone_unavailable(&e), e)))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7139f1fed58ed1b7497a3cda2c560a41ed4d2ed99baf90ba12fa0663a12df10d Hash the supplied bytes through sha2 and encode its digest.
pub fn sha256(bytes: &[u8]) -> String {
    digest_text(Sha256::digest(bytes).into())
}
#[cfg(not(verus_keep_ghost))]
struct SnapshotNumberView<'a>(&'a Value);

#[cfg(not(verus_keep_ghost))]
impl Serialize for SnapshotNumberView<'_> {
    // verus-boundary 02f725dbce7999066fb3da68f6e2602646401ca09a33b7c075957031eec18c35 Implement serde's recursive array and map serializer with the runner's binary64 number encoding.
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self.0 {
            // The runner computes semantic digests with ECMAScript binary64 numbers.
            Value::Number(number) => serializer.serialize_f64(
                number
                    .as_f64()
                    .ok_or_else(|| serde::ser::Error::custom("invalid JSON number"))?,
            ),
            Value::Array(values) => serializer.collect_seq(values.iter().map(SnapshotNumberView)),
            Value::Object(fields) => serializer.collect_map(
                fields
                    .iter()
                    .map(|(key, value)| (key, SnapshotNumberView(value))),
            ),
            value => value.serialize(serializer),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 01e41c210d96124b8681b1d635e55f60c52f756d61de0651c25bc2a224dcefca Serialize the numeric projection using serde_jcs.
pub fn canonical(value: &Value) -> Result<Vec<u8>, String> {
    serde_jcs::to_vec(&SnapshotNumberView(value)).map_err(|e| e.to_string())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4170090cf49cdcc111bfaedeb6baa28b7831d33b8643ffbff88c0c79c82ac5e9 Forward canonical JSON bytes to the SHA-256 provider.
pub fn digest(value: &Value) -> Result<String, String> {
    Ok(sha256(&canonical(value)?))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 279ad986d9a73a0b5e3d75bdbd7b14630156f4ad695261c66bc6aa48f3dcbf4d Borrow UTF-8 bytes for the verified digest recognizer.
pub fn is_digest(s: &str) -> bool {
    valid_identity(s.as_bytes(), IdentityKind::Digest)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a48e09d641f7d2689c04842b1893b326a1161ec1b93836a9a16bb775fe6593e4 Format the rejected UTF-8 path from the verified relative-address decision.
pub fn relative_path(value: &str) -> Result<(), String> {
    path_allowed(value.as_bytes(), PathKind::Relative)
        .then_some(())
        .ok_or_else(|| format!("invalid relative path: {value:?}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 236ddd3049f0249ea57c4a2ff3d47197493cec4ac8cc90b49f9f5c0e9cb6e516 Supply the fixed host directory and UTF-8 bytes to the verified prefix and path check.
pub fn valid_host_state_path(value: &str) -> bool {
    state_address(value.as_bytes(), b".chrono-harness/state/")
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary fca2aa92a7d72beb841ae08c2ffadc983f6dd9d12625f054ffb66aa87b1f5367 Supply root-relative path components and format native inspection errors.
pub fn no_symlink_parents(root: &Path, relative: &str) -> Result<PathBuf, String> {
    relative_path(relative)?;
    inspect_components(
        root.to_path_buf(),
        Path::new(relative),
        |prefix| format!("symlink path is not allowed: {}", prefix.display()),
        |_, e| e.to_string(),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary edad7cbbe4e02e729f15e2cc4f2bcc42fb70e7af012f00cb9518731ab19d0213 Feed the native component iterator and symlink_metadata observations to the verified first-error traversal.
fn inspect_components(
    start: PathBuf,
    path: &Path,
    linked: impl Fn(&Path) -> String,
    failed: impl Fn(&Path, std::io::Error) -> String,
) -> Result<PathBuf, String> {
    let parts = path.components();
    let count = parts.clone().count();
    let (_, prefix) = super::retained_shape::validate_entries(
        (parts, start),
        count,
        |(mut parts, mut prefix)| {
            let invalid = || format!("E_INPUT_PATH: non-normal input path: {}", path.display());
            let part = parts.next().ok_or_else(invalid)?;
            admit_component(
                matches!(
                    part,
                    std::path::Component::RootDir
                        | std::path::Component::Prefix(_)
                        | std::path::Component::Normal(_)
                ),
                invalid,
            )?;
            prefix.push(part);
            let metadata = fs::symlink_metadata(&prefix)
                .map(|entry| entry.file_type().is_symlink())
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e));
            inspect_prefix(metadata, || linked(&prefix), |e| failed(&prefix, e))?;
            Ok::<_, String>((parts, prefix))
        },
    )?;
    Ok(prefix)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3db1bb78aadeaccf6b836486e8c62ecb8823c896f91c0780c5fa878716e791e1 Supply Read, write_all and sha2 updates on the same borrowed block to the verified copy loop.
pub fn copy_hashed(mut input: impl Read, mut output: impl Write) -> Result<(String, u64), String> {
    let mut hash = Sha256::new();
    let mut buffer = [0u8; 64 * 1024];
    let (_, length) = copy_blocks(
        (&mut input, &mut output, &mut hash, &mut buffer[..]),
        |(input, output, hash, buffer)| {
            let count = input.read(buffer).map_err(|e| e.to_string())?;
            Ok(((input, output, hash, buffer), count as u64))
        },
        |(input, output, hash, buffer), count| {
            let bytes = &buffer[..count as usize];
            output.write_all(bytes).map_err(|e| e.to_string())?;
            hash.update(bytes);
            Ok((input, output, hash, buffer))
        },
    )?;
    Ok((digest_text(hash.finalize().into()), length))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2f9293913adfd34c93a312fe2a36e2bcbb1abaf95cafa3b0a3333fac13542082 Supply the open descriptor's file type and forward its contents to the stream hasher.
pub fn file_identity(path: &Path) -> Result<(String, u64), String> {
    let input = fs::File::open(path).map_err(|e| e.to_string())?;
    admit_component(
        input.metadata().map_err(|e| e.to_string())?.is_file(),
        || format!("not a regular input file: {}", path.display()),
    )?;
    copy_hashed(input, std::io::sink())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 593378888f7b237fa03738dc16ebcafd4d4aa37d7e89d6d7c8343d5dc384782b Pass the filesystem observation, read callback and native diagnostics to the verified dispatch.
pub fn observe_file(path: &Path) -> Result<Option<(String, u64)>, String> {
    inspect_components(
        PathBuf::new(),
        path,
        |prefix| format!("E_INPUT_PATH: symlink input: {}", prefix.display()),
        |prefix, e| format!("E_INPUT_PATH: {}: {e}", prefix.display()),
    )?;
    let metadata = fs::symlink_metadata(path)
        .map(|entry| entry.is_file())
        .map_err(|error| (error.kind() == std::io::ErrorKind::NotFound, error));
    read_observed(
        classify_file_observation(metadata),
        || file_identity(path),
        || format!("not a regular input file: {}", path.display()),
        |error| format!("E_INPUT_PATH: {}: {error}", path.display()),
    )
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SdkAlias {
    pub platform: String,
    pub sdk_root: String,
    pub resolved: String,
    links: Vec<Link>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Link {
    path: String,
    target: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a56626c58c59d6a78be249ab3786ffcdc6c03ff7bee5c0f096309d42761e216d Borrow the optional tail after one Unix root separator for the verified component check.
fn absolute_normal(path: &str) -> bool {
    absolute_components(path.strip_prefix('/').map(str::as_bytes))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SystemAlias {
    pub platform: String,
    pub resolved: String,
    links: Vec<Link>,
}

#[cfg(not(verus_keep_ghost))]
impl SystemAlias {
    // verus-boundary 1af8f309132a486c6df54c61ffd75680fee42affd6171babad3760fbe66c38b8 Project Unix paths and format the verified system platform, link and chain checks.
    pub(crate) fn validate(&self, platform: Option<&str>) -> Result<(), String> {
        let shape = alias_shape(
            alias_platform(platform, &self.platform, true),
            absolute_normal(&self.resolved),
            None,
            valid_chain(&self.links, true, |link| {
                let target = link.target.strip_prefix('/').unwrap_or(&link.target);
                absolute_normal(&link.path)
                    && path_allowed(target.as_bytes(), PathKind::SystemTarget)
            }),
        );
        admit_component(shape, || {
            format!("E_INPUT_PATH: invalid system alias at {}", self.resolved)
        })
    }
}

#[cfg(not(verus_keep_ghost))]
impl SdkAlias {
    // verus-boundary ec801ecc1411d6153ab4dd5c75027bd8ea15fec04cf0e12ba27afdc5260260e3 Supply SDK suffix and path observations and format platform and chain diagnostics.
    pub(crate) fn validate(&self, platform: Option<&str>) -> Result<(), String> {
        let platform_ok = alias_platform(platform, &self.platform, false);
        admit_component(platform_ok, || {
            format!(
                "E_INPUT_PATH: SDK platform mismatch at {}: declared {}, selected {}",
                self.sdk_root,
                self.platform,
                platform.unwrap_or("<none>")
            )
        })?;
        let shape = alias_shape(
            platform_ok,
            absolute_normal(&self.resolved),
            Some((
                absolute_normal(&self.sdk_root),
                self.sdk_root.ends_with(".sdk"),
            )),
            valid_chain(&self.links, false, |link| {
                absolute_normal(&link.path)
                    && path_allowed(link.target.as_bytes(), PathKind::SdkTarget)
            }),
        );
        admit_component(shape, || {
            format!(
                "E_INPUT_PATH: invalid SDK alias declaration at {}",
                self.sdk_root
            )
        })
    }

    /// Bind the requested file and the complete chain to one physical SDK.
    /// Only v5 treats the first relative SDK component as a logical name.
    // verus-boundary 991a524411ded19e502996a4091759c5be9549da66fadfc46b75f6fae899024e Supply native path equality and strip_prefix observations to the verified declaration comparison.
    pub fn bind_declaration(
        &self,
        declared: &Self,
        location: &str,
        current: bool,
    ) -> Option<String> {
        let root = Path::new(&self.sdk_root);
        let logical = Path::new(location);
        let fixed = declared.sdk_root.starts_with('/');
        let selected = Path::new(&declared.sdk_root);
        let normal = if fixed {
            absolute_normal(location)
        } else {
            path_allowed(location.as_bytes(), PathKind::Normal)
        };
        let parent = root.parent()?;
        let rebase = sdk_rebase(
            current,
            fixed,
            declared.sdk_root.contains('/'),
            declared.sdk_root.ends_with(".sdk"),
        )?;
        let expand = |path: &Path| match path.strip_prefix(selected) {
            Ok(suffix) if rebase => root.join(suffix),
            _ => parent.join(path),
        };
        let relative = |physical: &str, expected: &str| {
            path_allowed(expected.as_bytes(), PathKind::Normal)
                && expand(Path::new(expected)) == Path::new(physical)
        };
        sdk_declaration(
            fixed,
            self == declared,
            sdk_descendant(normal, logical.starts_with(selected), logical == selected),
            (
                self.platform == declared.platform,
                relative(&self.sdk_root, &declared.sdk_root),
                relative(&self.resolved, &declared.resolved),
            ),
            &self.links,
            &declared.links,
            |a, b| (a.target == b.target, relative(&a.path, &b.path)),
        )
        .then(|| expand(logical).into_os_string().into_string().ok())
        .flatten()
    }

    /// Observe only the named components. Each directory hop must be the selected SDK
    /// root (or its next sibling); each file hop must be the current terminal name.
    // verus-boundary fdf848b840fdd244c357f8925bf5dbcf4840907de2158208cfc8b86d28d29b10 Supply native component and link cursors, metadata and read_link to the verified traversal and hop decisions.
    pub fn resolve(&self, location: &str) -> Result<PathBuf, String> {
        self.validate(Some(&self.platform))?;
        let sdk_root = PathBuf::from(&self.sdk_root);
        let logical = sdk_root.parent().ok_or("invalid SDK root")?.join(location);
        admit_component(
            sdk_descendant(
                logical.to_str().is_some_and(absolute_normal),
                logical.starts_with(&sdk_root),
                logical == sdk_root,
            ),
            || format!("E_INPUT_PATH: SDK input outside selected SDK: {location}"),
        )?;
        let components = logical.components().peekable();
        let links = self.links.iter().peekable();
        let count = sdk_hops(components.clone().count(), links.len())?;
        let cursor = (components, links, PathBuf::new(), sdk_root, true);
        let (_, _, path, _, _) = super::retained_shape::validate_entries(
            cursor,
            count,
            |(components, mut links, path, sdk_root, advance)| {
                let (mut components, path) =
                    sdk_component((components, path), advance, |(mut components, mut path)| {
                        let part = components.next().ok_or_else(|| {
                            let unused = links
                                .peek()
                                .map(|link| link.path.as_str())
                                .unwrap_or_default();
                            format!("E_INPUT_PATH: unobserved SDK alias: {unused}")
                        })?;
                        path.push(part);
                        Ok((components, path))
                    })?;
                let terminal = components.peek().is_none();
                let fail = |message: &str| format!("E_INPUT_PATH: {}: {message}", path.display());
                let metadata = fs::symlink_metadata(&path).map_err(|e| fail(&e.to_string()))?;
                let declared = links
                    .peek()
                    .is_some_and(|link| Path::new(&link.path) == path);
                let follow = sdk_hop(
                    terminal,
                    metadata.is_symlink(),
                    declared,
                    path == sdk_root,
                    metadata.is_file(),
                    metadata.is_dir(),
                )
                .map_err(fail)?;
                let ((links, path, sdk_root), advance) = sdk_advance(
                    (links, path, sdk_root),
                    follow,
                    |(mut links, mut path, mut sdk_root)| {
                        let fail =
                            |message: &str| format!("E_INPUT_PATH: {}: {message}", path.display());
                        let link = links.next().ok_or_else(|| fail("undeclared SDK symlink"))?;
                        let target = fs::read_link(&path).map_err(|e| fail(&e.to_string()))?;
                        let replace_root = sdk_target(
                            terminal,
                            target.as_os_str() == std::ffi::OsStr::new(&link.target),
                            link.target.ends_with(".sdk"),
                            || {
                                format!(
                                    "SDK alias target differs: expected {}, observed {}",
                                    link.target,
                                    target.display()
                                )
                            },
                        )
                        .map_err(|e| fail(&e))?;
                        path.set_file_name(&link.target);
                        if replace_root {
                            sdk_root.clone_from(&path);
                        }
                        Ok((links, path, sdk_root))
                    },
                )?;
                Ok::<_, String>((components, links, path, sdk_root, advance))
            },
        )?;
        admit_component(path == Path::new(&self.resolved), || {
            format!(
                "E_INPUT_PATH: SDK resolved path differs: expected {}, observed {}",
                self.resolved,
                path.display()
            )
        })?;
        Ok(path)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b10bff70cb4492e249d5ded6746da2d7df3e7f1b95fdecf9cbd02bef7589d943 Deserialize through serde's duplicate-rejecting map visitor and render its quoted duplicate-key diagnostic.
pub fn json(bytes: &[u8]) -> Result<serde_json::Value, String> {
    let value: serde_yaml_ng::Value =
        serde_json::from_slice(bytes).map_err(|error: serde_json::Error| {
            let message = error.to_string();
            if let Some((key, location)) = message
                .strip_prefix("duplicate entry with key ")
                .and_then(|tail| tail.rsplit_once(" at line "))
                .and_then(|(quoted, at)| litrs::StringLit::parse(quoted).ok().map(|key| (key, at)))
            {
                return format!("duplicate JSON member {} at line {location}", key.value());
            }
            message
        })?;
    serde_json::to_value(value).map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 07e84e8af8a192d4d1a18cf88b8da235243cdbd3c171297d4a66008963552655 Deserialize a JSON value into the caller's serde type.
pub fn decode<T: serde::de::DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    serde_json::from_value(json(bytes)?).map_err(|e| e.to_string())
}
