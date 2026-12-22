//! Snapshot transport, not dependency discovery or a governance verdict.
#![allow(unexpected_cfgs)]
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

verus! {
#[verifier::prophetic]
pub open spec fn decoded_before<T, F: Fn(&T) -> Option<String>>(args: Seq<T>, decode: F, prefix: Seq<String>) -> bool {
    forall|i: int| 0 <= i < prefix.len() ==> #[trigger] decode.ensures((&args[i],), Some(prefix[i]))
}

/// Argument indices exclude argv[0]. An error identifies the first item the
/// OS adapter could not convert, before the command sees any arguments.
pub(crate) fn decode_args<T, F: Fn(&T) -> Option<String>>(args: &[T], decode: F)
    -> (out: Result<Vec<String>, usize>)
    requires forall|v: &T| decode.requires((v,)),
    ensures match out {
        Ok(decoded) => decoded.len() == args.len()
            && forall|i: int| 0 <= i < args.len() ==>
                #[trigger] decode.ensures((&args@[i],), Some(decoded@[i])),
        Err(bad) => bad < args.len() && decode.ensures((&args@[bad as int],), None)
            && exists|prefix: Seq<String>| prefix.len() == bad && #[trigger] decoded_before(args@, decode, prefix),
    },
{
    let mut decoded = Vec::new();
    let mut i = 0;
    while i < args.len()
        invariant i == decoded.len(), i <= args.len(),
            forall|v: &T| decode.requires((v,)),
            forall|j: int| 0 <= j < i ==> #[trigger] decode.ensures((&args@[j],), Some(decoded@[j])),
        decreases args.len() - i,
    {
        let Some(text) = decode(&args[i]) else {
            assert(decoded_before(args@, decode, decoded@));
            assert(decode.ensures((&args@[i as int],), None));
            return Err(i);
        };
        decoded.push(text);
        i += 1;
    }
    Ok(decoded)
}

#[derive(Clone, Copy)]
pub enum InputKind { Capture, CaptureDelta, Compose, Pair }

pub(crate) fn dispatch<T, C, D, M, P>(kind: InputKind, capture: C, delta: D, compose: M, pair: P)
    -> (out: T)
    where C: FnOnce() -> T, D: FnOnce() -> T, M: FnOnce() -> T, P: FnOnce() -> T
    requires kind is Capture ==> capture.requires(()), kind is CaptureDelta ==> delta.requires(()),
        kind is Compose ==> compose.requires(()), kind is Pair ==> pair.requires(()),
    ensures match kind {
        InputKind::Capture => capture.ensures((), out),
        InputKind::CaptureDelta => delta.ensures((), out),
        InputKind::Compose => compose.ensures((), out),
        InputKind::Pair => pair.ensures((), out),
    },
{
    match kind {
        InputKind::Capture => capture(),
        InputKind::CaptureDelta => delta(),
        InputKind::Compose => compose(),
        InputKind::Pair => pair(),
    }
}

pub(crate) fn export_policy<O, P>(consumer: Option<bool>, output: O, primary: P)
    -> (out: Result<(), String>)
    where O: FnOnce() -> Result<bool, String>, P: FnOnce() -> Result<bool, String>
    requires consumer.is_none() ==> output.requires(()),
        consumer == Some(true) || (consumer.is_none() && output.ensures((), Ok::<bool, String>(false)))
            ==> primary.requires(()),
    ensures match consumer {
        None => match out {
            Ok(()) => output.ensures((), Ok::<bool, String>(false)) && primary.ensures((), Ok::<bool, String>(false)),
            Err(e) => output.ensures((), Err::<bool, String>(e)) ||
                (output.ensures((), Ok::<bool, String>(false)) && primary.ensures((), Err::<bool, String>(e))) ||
                (e@ == "E_INPUT_RETENTION: adopted input export requires --report-consumer ID"@
                 && (output.ensures((), Ok::<bool, String>(true)) ||
                    (output.ensures((), Ok::<bool, String>(false)) && primary.ensures((), Ok::<bool, String>(true))))),
        },
        Some(nonempty) => match out {
            Ok(()) => nonempty && primary.ensures((), Ok::<bool, String>(true)),
            Err(e) => (nonempty && primary.ensures((), Err::<bool, String>(e))) ||
                ((!nonempty || primary.ensures((), Ok::<bool, String>(false)))
                && e@ == "E_INPUT_RETENTION: caller handoff requires a nonempty consumer and adopted primary output"@),
        },
    },
{
    match consumer {
        None => if output()? || primary()? {
            Err("E_INPUT_RETENTION: adopted input export requires --report-consumer ID".to_string())
        } else { Ok(()) },
        Some(valid) => if !valid || !primary()? {
            Err("E_INPUT_RETENTION: caller handoff requires a nonempty consumer and adopted primary output".to_string())
        } else { Ok(()) },
    }
}

pub(crate) fn release_base(base: &str, candidate: &str, commit: Result<&str, String>)
    -> (out: Result<(), String>)
    ensures out.is_ok() == (base@ != candidate@ && (commit matches Ok(c) && c@ == base@)),
        out matches Err(e) ==> if base@ != candidate@ && commit.is_err() { commit == Err::<&str, String>(e) }
            else { e@ == "E_INPUT_SCOPE: release files require the distinct base of the fixed DELTA"@ },
{
    if base == candidate || commit? != base {
        Err("E_INPUT_SCOPE: release files require the distinct base of the fixed DELTA".to_string())
    } else { Ok(()) }
}

pub(crate) fn release_scope(kind: InputKind, release: bool, base: bool, candidate: bool)
    -> (out: Result<bool, String>)
    ensures match out {
        Ok(chosen) => chosen == release && (release || !(kind is Capture) || (!base && !candidate)),
        Err(e) => !release && kind is Capture && (base || candidate)
            && e@ == "E_USAGE: capture accepts DELTA identities with --release-toolchains"@,
    },
{
    if !release && matches!(kind, InputKind::Capture) && (base || candidate) {
        Err("E_USAGE: capture accepts DELTA identities with --release-toolchains".to_string())
    } else { Ok(release) }
}

pub enum InputAction<'a> {
    Version,
    Help,
    Command(InputCommand<'a>),
}

/// The validated command borrows its original argv; no second option inventory is built.
pub struct InputCommand<'a> {
    pub kind: InputKind,
    pub arguments: &'a [String],
}

pub struct MissingInputOption<'a> {
    pub key: &'a str,
}

pub open spec fn input_kind(text: Seq<char>) -> Option<InputKind> {
    if text == "capture"@ { Some(InputKind::Capture) }
    else if text == "capture-delta"@ { Some(InputKind::CaptureDelta) }
    else if text == "compose"@ { Some(InputKind::Compose) }
    else if text == "pair"@ { Some(InputKind::Pair) }
    else { None }
}

pub open spec fn input_key_allowed(kind: InputKind, key: Seq<char>) -> bool {
    key == "--host-root"@ || key == "--output"@ || key == "--report-consumer"@ || match kind {
        InputKind::Capture => key == "--config"@ || key == "--commit"@ || key == "--unit"@
            || key == "--base"@ || key == "--candidate"@ || key == "--release-toolchains"@ || key == "--candidate-root"@,
        InputKind::CaptureDelta => key == "--config"@ || key == "--commit"@
            || key == "--base"@ || key == "--candidate"@ || key == "--scope"@ || key == "--unit"@
            || key == "--release-toolchains"@ || key == "--candidate-root"@,
        InputKind::Compose => key == "--config"@ || key == "--base"@ || key == "--candidate"@
            || key == "--manifest"@ || key == "--receipt"@,
        InputKind::Pair => key == "--base-snapshot"@ || key == "--candidate-snapshot"@
            || key == "--base-root"@ || key == "--candidate-root"@,
    }
}

fn allowed_input_key(kind: InputKind, key: &str) -> (allowed: bool)
    ensures allowed == input_key_allowed(kind, key@),
{
    key == "--host-root" || key == "--output"
        || key == "--report-consumer"
        || match kind {
            InputKind::Capture => key == "--config"
                || key == "--commit" || key == "--unit"
                || key == "--base" || key == "--candidate" || key == "--release-toolchains" || key == "--candidate-root",
            InputKind::CaptureDelta => key == "--config" || key == "--commit"
                || key == "--base" || key == "--candidate"
                || key == "--scope" || key == "--unit" || key == "--release-toolchains" || key == "--candidate-root",
            InputKind::Compose => key == "--config"
                || key == "--base" || key == "--candidate"
                || key == "--manifest" || key == "--receipt",
            InputKind::Pair => key == "--base-snapshot"
                || key == "--candidate-snapshot"
                || key == "--base-root" || key == "--candidate-root",
        }
}

pub open spec fn input_prefix_valid(args: Seq<String>, kind: InputKind, pairs: int) -> bool {
    0 <= pairs <= (args.len() - 1) / 2 && forall|i: int| 0 <= i < pairs ==>
        input_key_allowed(kind, (#[trigger] args[1 + 2 * i])@)
        && forall|j: int| 0 <= j < i ==> (#[trigger] args[1 + 2 * j])@ != args[1 + 2 * i]@
}

pub open spec fn input_command_valid(command: InputCommand) -> bool {
    let args = command.arguments@;
    args.len() > 0 && args.len() % 2 == 1 && input_kind(args[0]@) == Some(command.kind)
        && input_prefix_valid(args, command.kind, (args.len() - 1) / 2)
}

pub open spec fn input_command_result(args: Seq<String>) -> Option<Seq<char>> {
    if args.len() == 0 { Some("E_USAGE: capture or pair required"@) }
    else if args.len() == 1 && (args[0]@ == "--version"@ || args[0]@ == "--help"@) { None }
    else { match input_kind(args[0]@) {
        None => Some("E_USAGE: unknown command"@),
        Some(kind) => if !input_prefix_valid(args, kind, (args.len() - 1) / 2) {
            Some("E_USAGE: unknown or duplicate option"@)
        } else if args.len() % 2 == 0 { Some("E_USAGE: option needs a value"@) }
        else { None },
    } }
}

/// Return the first matching complete key/value pair from the specified original prefix.
fn find_input_option(args: &[String], pairs: usize, key: &str) -> (found: Option<usize>)
    requires args.len() > 0, pairs <= (args.len() - 1) / 2,
    ensures match found {
        Some(i) => i < pairs && args@[1 + 2 * i]@ == key@
            && forall|j: int| 0 <= j < i ==> (#[trigger] args@[1 + 2 * j])@ != key@,
        None => forall|j: int| 0 <= j < pairs ==> (#[trigger] args@[1 + 2 * j])@ != key@,
    },
{
    let mut i = 0;
    while i < pairs
        invariant args.len() > 0, pairs <= (args.len() - 1) / 2, i <= pairs,
            forall|j: int| 0 <= j < i ==> (#[trigger] args@[1 + 2 * j])@ != key@,
        decreases pairs - i,
    {
        if args[1 + 2 * i].as_str() == key { return Some(i); }
        i += 1;
    }
    None
}

impl<'a> InputCommand<'a> {
    pub fn option(&self, key: &str) -> (value: Option<&'a str>)
        requires input_command_valid(*self),
        ensures match value {
            Some(value) => exists|i: int| 0 <= i < (self.arguments@.len() - 1) / 2
                && (#[trigger] self.arguments@[1 + 2 * i])@ == key@ && value@ == self.arguments@[2 + 2 * i]@,
            None => forall|i: int| 0 <= i < (self.arguments@.len() - 1) / 2
                ==> (#[trigger] self.arguments@[1 + 2 * i])@ != key@,
        },
    {
        match find_input_option(self.arguments, (self.arguments.len() - 1) / 2, key) {
            Some(i) => Some(self.arguments[2 + 2 * i].as_str()),
            None => None,
        }
    }

    pub fn required<'k>(&self, key: &'k str) -> (value: Result<&'a str, MissingInputOption<'k>>)
        requires input_command_valid(*self),
        ensures match value {
            Ok(value) => exists|i: int| 0 <= i < (self.arguments@.len() - 1) / 2
                && (#[trigger] self.arguments@[1 + 2 * i])@ == key@ && value@ == self.arguments@[2 + 2 * i]@,
            Err(error) => error.key@ == key@
                && forall|i: int| 0 <= i < (self.arguments@.len() - 1) / 2
                    ==> (#[trigger] self.arguments@[1 + 2 * i])@ != key@,
        },
    {
        match self.option(key) {
            Some(value) => Ok(value),
            None => Err(MissingInputOption { key }),
        }
    }
}

pub fn parse_input_command(args: &[String]) -> (out: Result<InputAction<'_>, String>)
    ensures match out {
        Err(error) => input_command_result(args@) == Some(error@),
        Ok(action) => input_command_result(args@).is_none() && match action {
            InputAction::Version => args@.len() == 1 && args@[0]@ == "--version"@,
            InputAction::Help => args@.len() == 1 && args@[0]@ == "--help"@,
            InputAction::Command(command) => input_command_valid(command) && command.arguments@ == args@,
        },
    },
{
    if args.len() == 0 { return Err("E_USAGE: capture or pair required".to_string()); }
    let first = args[0].as_str();
    if args.len() == 1 && first == "--version" { return Ok(InputAction::Version); }
    if args.len() == 1 && first == "--help" { return Ok(InputAction::Help); }
    let kind = if first == "capture" { InputKind::Capture }
        else if first == "capture-delta" { InputKind::CaptureDelta }
        else if first == "compose" { InputKind::Compose }
        else if first == "pair" { InputKind::Pair }
        else { return Err("E_USAGE: unknown command".to_string()); };
    let pairs = (args.len() - 1) / 2;
    let mut i = 0;
    while i < pairs
        invariant args.len() > 0, pairs == (args.len() - 1) / 2, i <= pairs,
            input_kind(args@[0]@) == Some(kind), input_prefix_valid(args@, kind, i as int),
        decreases pairs - i,
    {
        let key = args[1 + 2 * i].as_str();
        if !allowed_input_key(kind, key) || find_input_option(args, i, key).is_some() {
            assert(!input_prefix_valid(args@, kind, pairs as int));
            return Err("E_USAGE: unknown or duplicate option".to_string());
        }
        proof {
            assert forall|j: int| 0 <= j < i + 1 implies
                input_key_allowed(kind, (#[trigger] args@[1 + 2 * j])@)
                    && forall|k: int| 0 <= k < j ==> (#[trigger] args@[1 + 2 * k])@ != args@[1 + 2 * j]@ by {
                if j < i { assert(input_key_allowed(kind, args@[1 + 2 * j]@)); }
            }
        }
        i += 1;
    }
    if args.len() % 2 == 0 { return Err("E_USAGE: option needs a value".to_string()); }
    Ok(InputAction::Command(InputCommand { kind, arguments: args }))
}

/// All current capture and composition paths use the same exact blob identity.
pub fn blob_identity_matches(actual: &str, actual_length: u64,
    expected: &str, expected_length: u64) -> (matches: bool)
    ensures matches == (actual@ == expected@ && actual_length == expected_length),
{
    actual == expected && actual_length == expected_length
}

/// Charge only the bytes the OS accepted. Reject a request above budget
/// before invoking the writer, and never debit a failed write.
pub(crate) fn write_with_limit<E, W: FnOnce() -> Result<usize, E>, F: FnOnce() -> E>(
    remaining: &mut u64, requested: usize, write: W, overflow: F,
) -> (result: Result<usize, E>)
    requires requested <= *old(remaining) ==> write.requires(()), overflow.requires(()),
    ensures match result {
        Ok(n) => requested <= *old(remaining) && n <= requested && write.ensures((), result)
            && *final(remaining) as int + n == *old(remaining) as int,
        Err(e) => *final(remaining) == *old(remaining) && if requested > *old(remaining) {
            overflow.ensures((), e)
        } else {
            write.ensures((), result) || (overflow.ensures((), e)
                && exists|n: usize| n > requested && #[trigger] write.ensures((), Ok::<usize, E>(n)))
        },
    },
{
    if requested as u64 > *remaining { return Err(overflow()); }
    match write() {
        Err(e) => Err(e),
        Ok(n) => {
            if n > requested { return Err(overflow()); }
            *remaining -= n as u64;
            Ok(n)
        }
    }
}

pub(crate) fn stage_complete(declared: u64, copied: u64, remaining: u64) -> (ok: bool)
    ensures ok == (copied == declared && remaining == 0),
{
    copied == declared && remaining == 0
}

pub(crate) fn admit_transfer(managed: bool, local_parent: bool) -> (out: Result<(), String>)
    ensures out.is_ok() == (!managed && local_parent),
        out matches Err(e) ==> e@ == "unexpected input transfer owner or directory"@,
{
    if managed || !local_parent { Err("unexpected input transfer owner or directory".to_string()) }
    else { Ok(()) }
}

/// The seal must be attempted even after the copy failed. Only a successful
/// copy and seal may return the observed identity.
pub(crate) fn seal_transfer<T, F: FnOnce() -> Result<(), String>>(
    copied: Result<T, String>, seal: F,
) -> (out: Result<T, String>)
    requires seal.requires(()),
    ensures match copied {
        Err(_) => out == copied && exists|r: Result<(), String>| #[trigger] seal.ensures((), r),
        Ok(_) => match out {
            Ok(_) => out == copied && seal.ensures((), Ok::<(), String>(())),
            Err(e) => seal.ensures((), Err::<(), String>(e)),
        },
    },
{
    let seal_result = seal();
    let identity = copied?;
    seal_result?;
    Ok(identity)
}

/// No stage is ready until both byte counters agree and the OS has synced it.
pub(crate) fn finish_stage<F: FnOnce() -> Result<(), String>, M: FnOnce() -> String>(
    declared: u64, remaining: u64, written: Result<(String, u64), String>, sync: F, mismatch: M,
) -> (out: Result<(String, u64), String>)
    requires match written {
        Err(_) => true,
        Ok((_, n)) => if n == declared && remaining == 0 { sync.requires(()) } else { mismatch.requires(()) },
    },
    ensures match written {
        Err(_) => out == written,
        Ok((_, n)) => if n == declared && remaining == 0 {
            match out {
                Ok(_) => out == written && sync.ensures((), Ok::<(), String>(())),
                Err(e) => sync.ensures((), Err::<(), String>(e)),
            }
        } else { out matches Err(e) && mismatch.ensures((), e) },
    },
{
    let (digest, copied) = written?;
    if !stage_complete(declared, copied, remaining) { return Err(mismatch()); }
    sync()?;
    Ok((digest, copied))
}

/// Find the first unsatisfied requirement in the caller's original order.
pub fn first_unsatisfied<'a>(rows: &[(&'a str, bool)]) -> (out: Option<&'a str>)
    ensures match out {
        Some(key) => exists|i: int| 0 <= i < rows.len() && #[trigger] rows@[i] == (key, false)
            && forall|j: int| 0 <= j < i ==> (#[trigger] rows@[j]).1,
        None => forall|i: int| 0 <= i < rows.len() ==> (#[trigger] rows@[i]).1,
    },
{
    let mut index = 0;
    while index < rows.len()
        invariant index <= rows.len(),
            forall|i: int| 0 <= i < index ==> (#[trigger] rows@[i]).1,
        decreases rows.len() - index,
    {
        let (key, satisfied) = rows[index];
        if !satisfied { return Some(key); }
        index += 1;
    }
    None
}

/// Capture checks the declared digest for installed inputs before copying.
pub fn installed_input_matches(installed: bool, actual: Option<&str>, expected: Option<&str>)
    -> (matches: bool)
    ensures matches == (!installed || match (actual, expected) {
        (Some(actual), Some(expected)) => actual@ == expected@,
        (None, None) => true,
        _ => false,
    }),
{
    !installed || match (actual, expected) {
        (Some(actual), Some(expected)) => actual == expected,
        (None, None) => true,
        _ => false,
    }
}

/// Missing fields are diagnosed in transport order, even when several are absent.
pub(crate) fn captured_reference<'a>(absent: bool, path: Option<&'a str>, digest: Option<&'a str>,
    length: Option<u64>, inline_error: &str)
    -> (result: Result<Option<(&'a str, &'a str, u64)>, String>)
    ensures match result {
        Ok(None) => absent,
        Ok(Some((p, d, n))) => !absent && path == Some(p) && digest == Some(d) && length == Some(n),
        Err(message) => !absent && if path.is_none() { message@ == inline_error@ }
            else if digest.is_none() { message@ == "missing captured file digest"@ }
            else { length.is_none() && message@ == "missing captured file length"@ },
    },
{
    if absent { return Ok(None); }
    let Some(p) = path else { return Err(inline_error.to_string()); };
    let Some(d) = digest else { return Err("missing captured file digest".to_string()); };
    let Some(n) = length else { return Err("missing captured file length".to_string()); };
    Ok(Some((p, d, n)))
}

pub(crate) fn reusable_blob(observation: Option<(String, u64)>, digest: &str, length: u64)
    -> (result: Result<bool, String>)
    ensures match observation {
        None => result == Ok::<bool, String>(false),
        Some((actual, size)) => if actual@ == digest@ && size == length {
            result == Ok::<bool, String>(true)
        } else {
            result matches Err(message) && message@ == "E_INPUT_BLOB: existing content does not match its address"@
        },
    },
{
    let Some((actual, size)) = observation else { return Ok(false); };
    if blob_identity_matches(actual.as_str(), size, digest, length) { Ok(true) }
    else { Err("E_INPUT_BLOB: existing content does not match its address".to_string()) }
}

pub(crate) fn after_release<T, F: FnOnce() -> T>(released: Result<(), String>, produce: F)
    -> (out: Result<T, String>)
    requires released.is_ok() ==> produce.requires(()),
    ensures match released {
        Ok(()) => out matches Ok(t) && produce.ensures((), t),
        Err(e) => out == Err::<T, String>(e),
    },
{
    released?;
    Ok(produce())
}

pub(crate) fn retain_reference(paths: &mut BTreeSet<String>, path: Option<String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(&*old(paths)),
    ensures btree_set_inv(&*final(paths)), final(paths)@ == match path {
        Some(name) => if old(paths).deep_view().contains(name@) { old(paths)@ } else { old(paths)@.insert(name) },
        None => old(paths)@,
    },
        final(paths).deep_view() == match path {
            Some(name) => old(paths).deep_view().insert(name@),
            None => old(paths).deep_view(),
        },
{
    broadcast use vstd::std_specs::btree::lemma_btree_set_insert_ensures_if_obeys_cmp_deep_eq;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    if let Some(name) = path {
        if !paths.insert(name) { assert(paths@ =~= old(paths)@); }
    }
}

spec fn referenced(rows: Seq<Option<String>>) -> Set<Seq<char>>
    decreases rows.len(),
{
    if rows.len() == 0 { Set::empty() }
    else {
        let prior = referenced(rows.drop_last());
        match rows.last() { None => prior, Some(s) => prior.insert(s@) }
    }
}

fn collect_references<I: artifacts::Entries<Option<String>>>(items: &mut I)
    -> (paths: BTreeSet<String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), old(items).observed().len() == 0,
    ensures final(items).ended(), paths.deep_view() == referenced(final(items).observed()),
{
    let mut paths = BTreeSet::new();
    loop
        invariant vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(&paths),
            paths.deep_view() == referenced(items.observed()),
        decreases items.remaining(),
    {
        let ghost prior = items.observed();
        let Some(path) = items.pull() else { return paths; };
        assert(items.observed().drop_last() =~= prior);
        assert(items.observed().last() == path);
        retain_reference(&mut paths, path);
        assert(paths.deep_view() =~= referenced(items.observed()));
    }
}

fn primary_export<'a, F: FnOnce() -> Result<&'a str, String>>(
    kind: InputKind, output: &'a str, receipt: F,
) -> (out: Result<&'a str, String>)
    requires kind is Compose ==> receipt.requires(()),
    ensures if kind is Compose { receipt.ensures((), out) } else { out == Ok::<&str, String>(output) },
{
    match kind { InputKind::Compose => receipt(), _ => Ok(output) }
}

/// A rejected handoff must never fall back to the unprotected payload.
fn deliver_export<'a, T, V, H, P, L>(consumer: Option<&'a str>, handoff: H, package: P, local: L)
    -> (out: Result<V, String>)
    where H: FnOnce(&'a str) -> Result<T, String>, P: FnOnce(T) -> V, L: FnOnce() -> V
    requires
        consumer matches Some(id) ==> handoff.requires((id,)),
        consumer.is_none() ==> local.requires(()),
        forall|t: T| package.requires((t,)),
    ensures match consumer {
        None => out matches Ok(v) && local.ensures((), v),
        Some(id) => match out {
            Err(e) => handoff.ensures((id,), Err::<T, String>(e)),
            Ok(v) => exists|t: T| #[trigger] handoff.ensures((id,), Ok::<T, String>(t))
                && package.ensures((t,), v),
        },
    },
{
    match transfer_reference(consumer, handoff)? {
        Some(declaration) => Ok(package(declaration)),
        None => Ok(local()),
    }
}

pub(crate) fn when_needed<T, F: FnOnce() -> Result<T, String>>(needed: bool, action: F)
    -> (out: Result<Option<T>, String>)
    requires needed ==> action.requires(()),
    ensures if !needed { out == Ok::<Option<T>, String>(None) }
        else { match out {
            Ok(Some(t)) => action.ensures((), Ok::<T, String>(t)),
            Err(e) => action.ensures((), Err::<T, String>(e)),
            Ok(None) => false,
        } },
{
    if needed { Ok(Some(action()?)) } else { Ok(None) }
}

pub(crate) fn prefer<T, F: FnOnce() -> Result<T, String>>(first: Option<T>, fallback: F)
    -> (out: Result<T, String>)
    requires first.is_none() ==> fallback.requires(()),
    ensures match first { Some(t) => out == Ok::<T, String>(t), None => fallback.ensures((), out) },
{
    match first { Some(t) => Ok(t), None => fallback() }
}

pub(crate) fn check_source(actual: &str, size: u64, length: u64, expected: Option<&str>)
    -> (ok: bool)
    ensures ok == (size == length && match expected { Some(d) => actual@ == d@, None => true }),
{
    size == length && match expected { Some(d) => actual == d, None => true }
}

pub(crate) fn required_digest<'a>(offered: Option<&'a str>, expected: Option<&'a str>) -> (out: Option<&'a str>)
    ensures out == if offered.is_some() { offered } else { expected },
{
    match offered { Some(d) => Some(d), None => expected }
}

pub(crate) fn owner_or_local<T, S, O, L>(adopted: bool, state: S, offer: O, local: L)
    -> (out: Result<T, String>)
    where O: FnOnce(S) -> Result<(S, String, Option<T>), String>,
        L: FnOnce(S, Option<String>) -> Result<T, String>
    requires adopted ==> offer.requires((state,)), !adopted ==> local.requires((state, None)),
        forall|next: S, digest: String| adopted &&
            #[trigger] offer.ensures((state,), Ok::<(S, String, Option<T>), String>((next, digest, None)))
                ==> local.requires((next, Some(digest))),
    ensures if !adopted { local.ensures((state, None), out) }
        else { (out matches Err(e) && offer.ensures((state,), Err::<(S, String, Option<T>), String>(e))) ||
            exists|next: S, digest: String, accepted: Option<T>|
                #[trigger] offer.ensures((state,), Ok::<(S, String, Option<T>), String>((next, digest, accepted)))
                && match accepted {
                    Some(t) => out == Ok::<T, String>(t),
                    None => local.ensures((next, Some(digest)), out),
                } },
{
    if !adopted { return local(state, None); }
    let (next, digest, accepted) = offer(state)?;
    assert(offer.ensures((state,), Ok::<(S, String, Option<T>), String>((next, digest, accepted))));
    match accepted { Some(t) => Ok(t), None => local(next, Some(digest)) }
}

pub(crate) fn transfer_reference<T, U, F: FnOnce(T) -> Result<U, String>>(source: Option<T>, send: F)
    -> (out: Result<Option<U>, String>)
    requires source matches Some(t) ==> send.requires((t,)),
    ensures match source {
        None => out == Ok::<Option<U>, String>(None),
        Some(t) => match out {
            Ok(Some(u)) => send.ensures((t,), Ok::<U, String>(u)),
            Ok(None) => false,
            Err(e) => send.ensures((t,), Err::<U, String>(e)),
        },
    },
{
    match source { None => Ok(None), Some(t) => Ok(Some(send(t)?)) }
}

pub(crate) fn transport_pair<T, C, P, U>(base: Result<T, String>, candidate: C, publish: P)
    -> (out: Result<U, String>)
    where C: FnOnce() -> Result<T, String>, P: FnOnce(T, T) -> Result<U, String>
    requires base.is_ok() ==> candidate.requires(()),
        forall|a: T, b: T| base == Ok::<T, String>(a) && candidate.ensures((), Ok::<T, String>(b))
            ==> publish.requires((a, b)),
    ensures match base {
        Err(e) => out == Err::<U, String>(e),
        Ok(a) => (out matches Err(e) && candidate.ensures((), Err::<T, String>(e)))
            || exists|b: T| #[trigger] candidate.ensures((), Ok::<T, String>(b))
                && publish.ensures((a, b), out),
    },
{
    let a = base?;
    let b = candidate()?;
    assert(candidate.ensures((), Ok::<T, String>(b)));
    publish(a, b)
}

/// Return the same payload only after the write and its references succeed.
fn deliver_snapshot<T, U, W, D, H>(value: T, write: W, dependencies: D, handoff: H)
    -> (out: Result<U, String>)
    where W: FnOnce(&T) -> Result<(), String>, D: FnOnce(&T) -> Result<(), String>,
          H: FnOnce(T) -> Result<U, String>
    requires write.requires((&value,)), dependencies.requires((&value,)), handoff.requires((value,)),
    ensures
        (out matches Err(e) && write.ensures((&value,), Err::<(), String>(e)))
        || (write.ensures((&value,), Ok::<(), String>(())) && (
            (out matches Err(e) && dependencies.ensures((&value,), Err::<(), String>(e)))
            || (dependencies.ensures((&value,), Ok::<(), String>(())) && handoff.ensures((value,), out))
        )),
{
    write(&value)?;
    dependencies(&value)?;
    handoff(value)
}

fn prepare_snapshot<P, O>(direct: bool, prepare: P, offer: O) -> (out: Result<bool, String>)
    where P: FnOnce() -> Result<(), String>, O: FnOnce() -> Result<bool, String>
    requires direct ==> prepare.requires(()), offer.requires(()),
    ensures if !direct { offer.ensures((), out) } else {
        (out matches Err(e) && prepare.ensures((), Err::<(), String>(e)))
        || (prepare.ensures((), Ok::<(), String>(())) && offer.ensures((), out))
    },
{
    if direct { prepare()?; }
    offer()
}

pub(crate) fn output_parent<F: FnOnce() -> Result<(), String>>(
    staging: bool, parent_is_state: Option<bool>, inspect: F,
) -> (out: Result<(), String>)
    requires !staging && parent_is_state == Some(false) ==> inspect.requires(()),
    ensures if staging { out matches Err(e) && e@ == "E_INPUT_PATH: output overlaps input staging"@ }
        else { match parent_is_state {
            None => out matches Err(e) && e@ == "E_INPUT_OUTPUT_PARENT: missing parent"@,
            Some(true) => out.is_ok(),
            Some(false) => inspect.ensures((), out),
        } },
{
    if staging { return Err("E_INPUT_PATH: output overlaps input staging".to_string()); }
    match parent_is_state {
        None => Err("E_INPUT_OUTPUT_PARENT: missing parent".to_string()),
        Some(true) => Ok(()),
        Some(false) => inspect(),
    }
}

pub(crate) fn local_snapshot<E, C, W>(managed: bool, present: E, compare: C, create: W)
    -> (out: Result<(), String>)
    where E: FnOnce() -> bool, C: FnOnce() -> Result<(), String>, W: FnOnce() -> Result<(), String>
    requires !managed ==> present.requires(()),
        !managed && present.ensures((), true) ==> compare.requires(()),
        !managed && present.ensures((), false) ==> create.requires(()),
    ensures if managed { out.is_ok() } else {
        (present.ensures((), true) && compare.ensures((), out)) ||
        (present.ensures((), false) && create.ensures((), out))
    },
{
    if managed { Ok(()) } else if present() { compare() } else { create() }
}

pub(crate) fn accept_link<F: FnOnce() -> Result<bool, String>>(
    link: Result<(), (bool, String)>, matches_existing: F,
) -> (out: Result<(), String>)
    requires link matches Err((true, _)) ==> matches_existing.requires(()),
    ensures match link {
        Ok(()) => out.is_ok(),
        Err((false, e)) => out == Err::<(), String>(e),
        Err((true, e)) => match out {
            Ok(()) => matches_existing.ensures((), Ok::<bool, String>(true)),
            Err(error) => matches_existing.ensures((), Err::<bool, String>(error)) ||
                (error == e && matches_existing.ensures((), Ok::<bool, String>(false))),
        },
    },
{
    match link {
        Ok(()) => Ok(()),
        Err((false, e)) => Err(e),
        Err((true, e)) => if matches_existing()? { Ok(()) } else { Err(e) },
    }
}

pub(crate) fn finish_publication<L, R>(managed: bool, link: L, remove: R)
    -> (out: Result<(), String>)
    where L: FnOnce() -> Result<(), String>, R: FnOnce() -> Result<(), String>
    requires !managed ==> link.requires(()),
        managed || link.ensures((), Ok::<(), String>(())) ==> remove.requires(()),
    ensures if managed { remove.ensures((), out) }
        else { (link.ensures((), Ok::<(), String>(())) && remove.ensures((), out))
            || (out matches Err(e) && link.ensures((), Err::<(), String>(e))) },
{
    if !managed { link()?; }
    remove()
}

pub(crate) fn admit_existing_snapshot(previous: &[u8], candidate: &[u8]) -> (result: Result<(), String>)
    ensures result.is_ok() == (previous@ == candidate@),
        result matches Err(error) ==> error@ == "E_SNAPSHOT_EXISTS: retain old snapshot; choose a new output path"@,
{
    let conflict = "E_SNAPSHOT_EXISTS: retain old snapshot; choose a new output path";
    if previous.len() != candidate.len() { return Err(conflict.to_string()); }
    let mut i = 0usize;
    while i < previous.len()
        invariant i <= previous.len(), previous.len() == candidate.len(),
            conflict@ == "E_SNAPSHOT_EXISTS: retain old snapshot; choose a new output path"@,
            forall|j: int| 0 <= j < i ==> #[trigger] previous@[j] == candidate@[j],
        decreases previous.len() - i,
    {
        if previous[i] != candidate[i] { return Err(conflict.to_string()); }
        i += 1;
    }
    assert(previous@ =~= candidate@);
    Ok(())
}

/// Admit the copied identity before the offline pair can publish its snapshot.
pub fn admit_transported_blob(actual: Option<&str>, actual_length: Option<u64>,
    expected: &str, expected_length: u64) -> (out: Result<(), String>)
    ensures out.is_ok() == (match actual {
        Some(digest) => digest@ == expected@ && actual_length == Some(expected_length),
        None => false,
    }),
        match out { Err(error) => error@ == "E_INPUT_BLOB: retained bytes differ from snapshot"@, _ => true, },
{
    let matches = match (actual, actual_length) {
        (Some(actual), Some(length)) => blob_identity_matches(actual, length, expected, expected_length),
        _ => false,
    };
    if matches { Ok(()) }
    else { Err("E_INPUT_BLOB: retained bytes differ from snapshot".to_string()) }
}
}

// The normal program enters main.rs as its binary root. The verification
// root includes those same decisions without compiling the CLI's OS adapter.
mod artifacts;
#[cfg(verus_keep_ghost)]
#[path = "main.rs"]
pub mod cli;
pub use artifacts::artifact_response_line;
#[cfg(verus_keep_ghost)]
pub(crate) use artifacts::{
    ensure_open, inspect_stage, owned_marker, reclaim_stage, reclaim_warning, release_workspace,
    require_owner, retention_enabled, retention_request, same_stage, stage_expired, stage_suffix,
};
mod command;
#[cfg(not(verus_keep_ghost))]
use artifacts::Store;
pub use command::response_parts;
#[cfg(verus_keep_ghost)]
pub(crate) use command::{command_error, command_status};
pub mod capture_mapping;
pub mod command_frame;
pub mod composition;
mod delta_capture;
#[cfg(not(verus_keep_ghost))]
pub use delta_capture::capture_delta;
#[cfg(any(verus_keep_ghost, feature = "test-support"))]
pub use delta_capture::delta_capture_endpoint;
#[cfg(verus_keep_ghost)]
pub(crate) use delta_capture::{endpoint_index, require_units};
pub mod retained_shape;
mod selection;
#[cfg(verus_keep_ghost)]
pub(crate) use selection::{
    DeltaScope, base_configuration, checked_checkout, endpoint_operation, inherited_variable,
    original_bytes, projected_row, response, route_scope,
};
#[cfg(any(verus_keep_ghost, feature = "test-support"))]
pub use selection::{Finding, contains_error, has_diagnostic, query_succeeded};
#[cfg(all(feature = "test-support", not(verus_keep_ghost)))]
pub mod test_support;
#[cfg(not(verus_keep_ghost))]
mod custody {
    //! Input callers own their exact output capability until handoff or last use.
    use super::*;

    /// Keep this value alive while using its retained paths. Serialization copies
    /// the snapshot, not its ownership; a different process needs an explicit handoff.
    pub struct Produced {
        pub(crate) value: Value,
        root: Store,
        primary: String,
    }

    impl std::ops::Deref for Produced {
        type Target = Value;
        // verus-boundary 9566adf37ef1fb524c8ac6305ef14c7d40049a801eccc0165882997d35c09c28 Expose the retained JSON value to serde consumers.
        fn deref(&self) -> &Value {
            &self.value
        }
    }
    impl std::fmt::Debug for Produced {
        // verus-boundary 43bca8c0bfae7f70ec58373a120f13e153fb62e3ba3e2f189b7fd9372d70cfd2 Delegate JSON formatting to serde_json.
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            std::fmt::Debug::fmt(&self.value, f)
        }
    }
    impl PartialEq for Produced {
        // verus-boundary 667917e83f5c7e4f6ee9e27474090029a2715aa6c367d668590f494db0d61751 Delegate comparison of the two payloads to serde_json.
        fn eq(&self, other: &Self) -> bool {
            self.value == other.value
        }
    }
    impl PartialEq<Value> for Produced {
        // verus-boundary 14d9c483c07051b69106b5266fb340ed3db2a6efa074d5a473336b76697c3f86 Delegate payload comparison to serde_json.
        fn eq(&self, other: &Value) -> bool {
            &self.value == other
        }
    }
    impl PartialEq<Produced> for Value {
        // verus-boundary 7beed8965d7126245f65333af0a11e4c5dd98c55aad809f5163048f65a41176c Delegate reverse payload comparison to serde_json.
        fn eq(&self, other: &Produced) -> bool {
            self == &other.value
        }
    }
    impl serde::Serialize for Produced {
        // verus-boundary 51e93cbd236b2d630075b419eedb3b22e15579126e687e290b34bbf279051b8e Forward the payload to serde without the live retention handle.
        fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            serde::Serialize::serialize(&self.value, serializer)
        }
    }
    impl Produced {
        // verus-boundary ecc79216664e07bdc19bb09a844fae0969509e906c17a8278f9356ff7b53e803 Bind the live store lease and JSON payload to the verified release-before-return rule.
        pub(crate) fn new(root: &Store, primary: &str, value: Value) -> Result<Self, String> {
            after_release(root.release_stage(), || Self {
                root: root.clone(),
                primary: primary.into(),
                value,
            })
        }
        // verus-boundary 9945d6b3bf6623c7626dc425d7b7720ee73996e2fe5d73f1ff292afcd2541a55 Send the consumer protection request to the retention service.
        pub fn handoff(&self, consumer: &str) -> Result<Value, String> {
            self.root.call(value!({"operation":"protect-consumer","producer":"full-original","path":self.primary,"consumer":consumer,"purpose":"调用方保管输入导出，直到后续使用完成或已交接，并释放此声明"}))
        }
    }

    // verus-boundary 992235d72d4a3862c67699d1545603e7951519dced6e4889b1ee4644d95be1d1 Project each serde file reference into verified set insertion and expose sorted paths to retention.
    pub(crate) fn blobs<'a>(snapshots: impl IntoIterator<Item = &'a Value>) -> Vec<String> {
        let mut rows = snapshots
            .into_iter()
            .filter_map(|snapshot| snapshot["files"].as_object())
            .flat_map(|files| files.values())
            .map(|file| file["blob"].as_str().map(str::to_owned));
        collect_references(&mut rows).into_iter().collect()
    }

    pub(crate) struct BoundedFile {
        file: fs::File,
        remaining: u64,
    }
    impl Write for BoundedFile {
        // verus-boundary be20b71ceb727ccbbbc7bf396d318a83386836ab7f0eda725df24fb39bace21b Bind the OS write and native error constructor to the verified byte budget.
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            write_with_limit(
                &mut self.remaining,
                bytes.len(),
                || self.file.write(bytes),
                || std::io::Error::other("E_INPUT_BLOB: source exceeds declared length"),
            )
        }
        // verus-boundary fe328333eb2d9f6eba930e9a6ec1a11015a0411ace1984939b64495abe732890 Call the underlying file writer's flush.
        fn flush(&mut self) -> std::io::Result<()> {
            self.file.flush()
        }
    }

    #[derive(serde::Deserialize)]
    struct Stage {
        path: PathBuf,
        managed: bool,
    }
    pub(crate) struct StagedBlob {
        pub path: PathBuf,
    }
    impl StagedBlob {
        // verus-boundary a5e026e4ee4148a51391de1b4bbc89f3c5a563f5809a8921bd0e7c53bcb73702 Open the existing stage without following symlinks and reserve its declared length.
        fn open_reserved(&self, length: u64) -> Result<fs::File, String> {
            use std::os::unix::fs::OpenOptionsExt;
            let file = fs::OpenOptions::new()
                .write(true)
                .custom_flags(libc::O_NOFOLLOW)
                .open(&self.path)
                .map_err(|e| e.to_string())?;
            files::reserve_payload(&file, length)
                .map_err(|e| format!("E_INPUT_BLOB: {}: {e}", self.path.display()))?;
            Ok(file)
        }

        // verus-boundary c092ca317c44abb0c718c79772eb0f3fcfb7be3538dd8d56e70b964dd5fa0665 Pass the producer's stage metadata, copy result and seal request to the verified transfer checks.
        pub(crate) fn copy_original(
            root: &Store,
            length: u64,
            artifacts: &Value,
            original: &str,
            transport: Option<&composition::ArtifactTransport>,
        ) -> Result<(Self, String, u64), String> {
            let directory = root.stage_directory()?;
            let relative = directory.strip_prefix(&**root).map_err(|e| e.to_string())?;
            // Runner bounds writes to its own descriptor. This temporary transfer
            // uses no full-original retention record, even on fully adopted hosts.
            let selected:Stage=root.call(value!({"operation":"new-stage","producer":"inputs-scratch","directory":relative,"prefix":"input-stage","suffix":".bytes","length":length,"outcome":null}))?;
            admit_transfer(
                selected.managed,
                selected.path.parent() == Some(directory.as_path()),
            )?;
            let stage = Self {
                path: selected.path,
            };
            #[derive(serde::Deserialize)]
            struct Identity {
                sha256: String,
                length: u64,
            }
            let result = stage.open_reserved(length).and_then(|_| root.call::<Identity>(value!({"operation":"copy-original","path":original,"transport":transport,"artifacts":artifacts,"target":stage.path,"length":length})));
            let identity = seal_transfer(
                result
                    .map_err(|e| format!("{e}; input staging original: {}", stage.path.display())),
                || root.call(value!({"operation":"seal-stage","path":stage.path,"outcome":null})),
            )?;
            Ok((stage, identity.sha256, identity.length))
        }
        // verus-boundary 65ab5ba0307b41753b05b349428cb238ca8b124eaf2499624ab053da020d3eaf Supply a reserved temporary file, the real write result and the OS sync call to finish_stage.
        pub fn write(
            root: &Store,
            length: u64,
            write: impl FnOnce(&mut BoundedFile) -> Result<(String, u64), String>,
        ) -> Result<(Self, String, u64), String> {
            let tmp = tempfile::Builder::new()
                .prefix("input-stage")
                .suffix(".bytes")
                .tempfile_in(root.stage_directory()?)
                .map_err(|e| e.to_string())?;
            let (_, path) = tmp.keep().map_err(|e| e.error.to_string())?;
            let stage = Self { path };
            let mut output = BoundedFile {
                file: stage.open_reserved(length)?,
                remaining: length,
            };
            let written = write(&mut output)
                .map_err(|e| format!("{e}; input staging original: {}", stage.path.display()));
            let (digest, copied) = finish_stage(
                length,
                output.remaining,
                written,
                || output.file.sync_all().map_err(|e| e.to_string()),
                || {
                    format!(
                        "E_INPUT_BLOB: source length changed; input staging original: {}",
                        stage.path.display()
                    )
                },
            )?;
            Ok((stage, digest, copied))
        }
    }
}

mod files;
#[cfg(not(verus_keep_ghost))]
use files as wire;
#[cfg(any(verus_keep_ghost, feature = "test-support"))]
pub use files::{
    FileObservation, PathKind, absolute_components, classify_file_observation, path_allowed,
    state_address,
};
#[cfg(verus_keep_ghost)]
pub(crate) use files::{
    alias_platform, alias_shape, attribute_count, clear_attributes, clone_fallback, clone_result,
    clone_status, copied_length, full_oid, inspect_prefix, permitted_at, read_observed,
    reservation_size, reserve_if_needed, sdk_advance, sdk_component, sdk_descendant, sdk_hop,
    sdk_hops, sdk_target, valid_chain,
};
#[cfg(not(verus_keep_ghost))]
use files::{copy_hashed, file_identity, json, no_symlink_parents, observe_file, sha256};
mod snapshot;
#[cfg(not(verus_keep_ghost))]
pub use composition::{Manifest as CompositionManifest, Source as CompositionSource, compose};
#[cfg(not(verus_keep_ghost))]
pub use custody::Produced;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use snapshot::snapshot_shape;
pub use snapshot::{
    EnvironmentBindingError, EnvironmentObservation, FieldError, InheritedEnvironment,
    admit_environment_binding, capture_inherited_environment, environment_key_registered,
    field_declared, first_field_error,
};
#[cfg(not(verus_keep_ghost))]
pub use snapshot::{SNAPSHOT_SCHEMA, SNAPSHOT_SCHEMA_V2, SNAPSHOT_SCHEMA_V3};
#[cfg(verus_keep_ghost)]
pub(crate) use snapshot::{alias_error, bind_selector, snapshot_schema_for, unknown_field};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::{Read, Seek, Write},
    path::{Path, PathBuf},
};
#[cfg(not(verus_keep_ghost))]
const BLOB_DIRECTORY: &str = ".chrono-harness/state/inputs/blobs";

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1c627ee5c5a3188ac7a234832b5673215ca8fbe207df97323b86c661c7a6b545 Resolve native components after the verified state-prefix check.
fn state(root: &Path, path: &str) -> Result<PathBuf, String> {
    files::admit_component(files::valid_host_state_path(path), || {
        "E_INPUT_PATH: output/reference must be within host state".into()
    })?;
    no_symlink_parents(root, path)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d3d46d504465142fcfc1ca9cb9275d6b71b2cd984c75dca4aaabe6f45e879267 Supply the native staging prefix, parent path and directory metadata to the output check.
fn output_path(root: &Path, path: &str) -> Result<PathBuf, String> {
    let target = state(root, path)?;
    let parent = target.parent();
    output_parent(
        target.starts_with(root.join(artifacts::STAGING)),
        parent.map(|dir| dir == root.join(".chrono-harness/state")),
        || {
            let parent = parent.ok_or("E_INPUT_OUTPUT_PARENT: missing parent")?;
            let metadata = fs::symlink_metadata(parent)
                .map_err(|e| format!("E_INPUT_OUTPUT_PARENT: {}: {e}", parent.display()))?;
            files::admit_component(metadata.is_dir(), || {
                format!(
                    "E_INPUT_OUTPUT_PARENT: {} is not a physical directory",
                    parent.display()
                )
            })
        },
    )?;
    Ok(target)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7f74636895762f3892c486dbf6357cc2d9e85a34648852d35753c3c3b5e7b30c Encode the JSON document before forwarding to byte publication.
fn publish(root: &Store, path: &str, v: &Value) -> Result<(), String> {
    let bytes = wire::canonical(v)?;
    publish_bytes(root, path, &bytes)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1fda5ffb831bd6c448de9bf777181dd9e94806634656e33d134d2654c369a55d Supply the retention reply, file reads and no-clobber writes to verified snapshot dispatch.
fn publish_bytes(root: &Store, path: &str, bytes: &[u8]) -> Result<(), String> {
    let target = output_path(root, path)?;
    let parent = target.parent().ok_or("snapshot parent")?;
    let managed = prepare_snapshot(
        parent == root.join(".chrono-harness/state"),
        || fs::create_dir_all(parent).map_err(|e| e.to_string()),
        || {
            root.publish_text(
                path,
                bytes,
                value!({"kind":"input-original","sha256":sha256(bytes),"length":bytes.len()}),
            )
        },
    )?;
    local_snapshot(
        managed,
        || target.exists(),
        || admit_existing_snapshot(&fs::read(&target).map_err(|e| e.to_string())?, bytes),
        || {
            let mut tmp = tempfile::NamedTempFile::new_in(root.stage_directory()?)
                .map_err(|e| e.to_string())?;
            tmp.write_all(bytes).map_err(|e| e.to_string())?;
            tmp.persist_noclobber(&target).map_err(|e| e.to_string())?;
            Ok(())
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 23cddde5772db214cc72225d1d080532a12611fbb87fc1e58a4f015134253156 Forward a local file to storage with no external digest declaration.
fn store(root: &Store, input: &Path) -> Result<Value, String> {
    store_checked(root, input, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 951b33b0d389e04cbbd4d8a3e085c4607ea0e893feed3fc221cb076ae8cac3cc Supply file handles, managed publication, clone and stream callbacks to the verified owner and second-read rules.
fn store_checked(
    root: &Store,
    input: &Path,
    expected: Option<(&str, u64)>,
) -> Result<Value, String> {
    let _input = input
        .strip_prefix(&**root)
        .ok()
        .and_then(|path| path.to_str())
        .map(|path| root.retain(path))
        .transpose()?;
    let not_file = || "E_INPUT_READ: not a regular file".to_string();
    files::admit_component(
        fs::metadata(input)
            .map_err(|e| format!("E_INPUT_READ: {}: {e}", input.display()))?
            .is_file(),
        not_file,
    )?;
    let file =
        fs::File::open(input).map_err(|e| format!("E_INPUT_READ: {}: {e}", input.display()))?;
    files::admit_component(
        file.metadata().map_err(|e| e.to_string())?.is_file(),
        not_file,
    )?;
    let length = file.metadata().map_err(|e| e.to_string())?.len();
    let mismatch = || {
        format!(
            "E_INPUT_READ: input digest or length differs: {}",
            input.display()
        )
    };
    files::admit_component(expected.is_none_or(|(_, size)| size == length), mismatch)?;
    let declared = expected.map(|(digest, _)| digest);
    owner_or_local(
        root.adopted(),
        file,
        |mut file| {
            let (sha256, size) =
                copy_hashed((&mut file).take(length.saturating_add(1)), std::io::sink())?;
            files::admit_component(size == length, || {
                "E_INPUT_BLOB: source length changed".into()
            })?;
            files::admit_component(check_source(&sha256, size, length, declared), mismatch)?;
            let path = format!("{BLOB_DIRECTORY}/{sha256}");
            let managed = root
                .publish_file(
                    &path,
                    input,
                    &sha256,
                    length,
                    value!({"kind":"input-blob","sha256":sha256,"length":length}),
                )
                .map_err(|e| format!("E_INPUT_BLOB: {e}"))?;
            let accepted = prefer(managed.then_some(true), || {
                existing_blob(root, &path, &sha256, length)
            })?;
            let record = accepted.then(|| value!({"blob":path,"sha256":sha256,"length":length}));
            Ok((file, sha256, record))
        },
        |mut file, declined| {
            // Retain the digest offered to the owner across the second read.
            let required = required_digest(declined.as_deref(), declared);
            let verify = |digest: &str, size| {
                files::admit_component(check_source(digest, size, length, required), mismatch)
            };
            #[cfg(any(target_os = "macos", target_os = "linux"))]
            let cloned = files::clone_stage(&file, &root.stage_directory()?)
                .map_err(|e| format!("E_INPUT_BLOB: clone {}: {e}", input.display()))?
                .map(|(stage, cloned)| {
                    let (digest, size) =
                        copy_hashed((&cloned).take(length.saturating_add(1)), std::io::sink())?;
                    verify(&digest, size)?;
                    cloned.sync_all().map_err(|e| e.to_string())?;
                    publish_blob(root, &stage.path().join("bytes"), digest, size)
                })
                .transpose()?;
            #[cfg(not(any(target_os = "macos", target_os = "linux")))]
            let cloned = None;
            prefer(cloned, || {
                when_needed(declined.is_some(), || {
                    file.rewind().map_err(|e| e.to_string())
                })?;
                let (stage, sha256, length) = custody::StagedBlob::write(root, length, |output| {
                    let (digest, size) = copy_hashed(file, output)?;
                    verify(&digest, size)?;
                    Ok((digest, size))
                })?;
                publish_blob(root, &stage.path, sha256, length)
            })
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0f172d9a4374b5129e6c31e52693c9a442e96805eae8caf5e6954966621c6e08 Supply the observed file identity at the state path to the verified reuse decision.
fn existing_blob(root: &Store, relative: &str, digest: &str, length: u64) -> Result<bool, String> {
    let path = state(root, relative)?;
    reusable_blob(observe_file(&path)?, digest, length)
}
// The caller hashes all bytes written to its private temporary file before publication.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4cbd5b24402ec7a36176b93112a8b78d2afd8a6dd3ddd68672f430f7a3e15e73 Bind retention, hard-link and stage-removal calls to the verified conflict and cleanup rules.
fn publish_blob(root: &Store, staged: &Path, sha256: String, length: u64) -> Result<Value, String> {
    fs::create_dir_all(state(root, BLOB_DIRECTORY)?).map_err(|e| e.to_string())?;
    let path = format!("{BLOB_DIRECTORY}/{sha256}");
    let target = state(root, &path)?;
    let managed = root
        .publish_file(
            &path,
            staged,
            &sha256,
            length,
            value!({"kind":"input-blob","sha256":sha256,"length":length}),
        )
        .map_err(|e| format!("E_INPUT_BLOB: {e}"))?;
    finish_publication(
        managed,
        || {
            accept_link(
                fs::hard_link(staged, &target).map_err(|e| {
                    (
                        e.kind() == std::io::ErrorKind::AlreadyExists,
                        format!("E_INPUT_BLOB: {e}"),
                    )
                }),
                || existing_blob(root, &path, &sha256, length),
            )
        },
        || fs::remove_file(staged).map_err(|e| format!("E_INPUT_BLOB: {e}")),
    )?;
    Ok(value!({"blob":path,"sha256":sha256,"length":length}))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0dfe925880e26073c57141f884b8acb81d17afc7fc7892064d50e395dbdb2f34 Forward the unscoped capture API to the selection-aware entry.
pub fn capture(root: &Path, config: &str, commit: &str, output: &str) -> Result<Produced, String> {
    capture_selected(root, config, commit, output, &Selection::All)
}
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub enum Selection {
    All,
    Unit { unit: String },
    Collect,
}
verus! {
pub(crate) fn live_selection(selection: &Selection) -> (out: Result<selection::CaptureScope<'_>, String>)
    ensures match selection {
        Selection::All => out == Ok::<selection::CaptureScope, String>(selection::CaptureScope::All),
        Selection::Unit { unit } => out matches Ok(selection::CaptureScope::Unit(id)) && id@ == unit@,
        Selection::Collect => out matches Err(e) &&
            e@ == "E_INPUT_SCOPE: collection consumes original snapshots; it does not capture live inputs"@,
    },
{
    match selection {
        Selection::All => Ok(selection::CaptureScope::All),
        Selection::Unit { unit } => Ok(selection::CaptureScope::Unit(unit.as_str())),
        Selection::Collect => Err("E_INPUT_SCOPE: collection consumes original snapshots; it does not capture live inputs".to_string()),
    }
}

}
pub(crate) enum CaptureSource<'a, S, K> {
    System(&'a S),
    Sdk(&'a K),
    Sysroot,
    Observed,
    Direct,
}

verus! {
pub(crate) fn capture_source<'a, S, K>(system: Option<&'a S>, sdk: Option<&'a K>, sysroot: bool, version: Option<u64>)
    -> (out: CaptureSource<'a, S, K>)
    ensures match out {
        CaptureSource::System(s) => system == Some(s),
        CaptureSource::Sdk(k) => system.is_none() && sdk == Some(k),
        CaptureSource::Sysroot => system.is_none() && sdk.is_none() && sysroot && version != Some(5u64),
        CaptureSource::Observed => system.is_none() && sdk.is_none() && (!sysroot || version == Some(5u64))
            && (version matches Some(v) && 2 <= v <= 5),
        CaptureSource::Direct => system.is_none() && sdk.is_none() && !sysroot
            && !(version matches Some(v) && 2 <= v <= 5),
    },
{
    if let Some(s) = system { CaptureSource::System(s) }
    else if let Some(k) = sdk { CaptureSource::Sdk(k) }
    else if sysroot && !matches!(version, Some(5)) { CaptureSource::Sysroot }
    else if matches!(version, Some(2 | 3 | 4 | 5)) { CaptureSource::Observed }
    else { CaptureSource::Direct }
}
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0644b1f25554a042543fc9fe26a23ec8198d68f750b5b8f4c0d3d4555aef2804 Forward native selection without a release-toolchain directory.
pub fn capture_selected(
    root: &Path,
    config: &str,
    commit: &str,
    output: &str,
    selection: &Selection,
) -> Result<Produced, String> {
    capture_selected_from(root, config, commit, output, selection, None, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c0619a9fbd661c98c0b4aa5ca3988805567668349a2d47d997048101065655a6 Open the store and request the checkout snapshot with the verified live scope.
fn capture_selected_from(
    root: &Path,
    config: &str,
    commit: &str,
    output: &str,
    selection: &Selection,
    release: Option<&Path>,
    baseline: Option<(&Path, &str)>,
) -> Result<Produced, String> {
    let ownership = Store::open(root)?;
    let root = &ownership;
    let scope = live_selection(selection)?;
    output_path(root, output)?;
    let endpoint = if let Some((candidate_root, candidate)) = baseline {
        let [old, _] =
            selection::baseline_endpoints(root, candidate_root, config, commit, candidate)?;
        old
    } else {
        let [endpoint] = selection::endpoints(
            root,
            config,
            commit,
            commit,
            [selection::EndpointView::CheckedOut(
                composition::CompositionEndpoint::Candidate,
            )],
        )?;
        endpoint
    };
    capture_endpoint(
        root,
        config,
        commit,
        output,
        &endpoint,
        scope,
        release,
        baseline.map(|(_, candidate)| (commit, candidate, commit)),
        |spec, input| command::run(root, spec, input),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 219b28e81c157199210dc01cf9f7bdb38f4132bceea1714cbd3132c56ba750a8 Supply environment reads, registered JSON rows and the post-copy alias request to verified traversal and scope checks.
fn capture_endpoint(
    root: &Store,
    config: &str,
    commit: &str,
    output: &str,
    endpoint: &selection::Endpoint,
    scope: selection::CaptureScope<'_>,
    release: Option<&Path>,
    baseline: Option<(&str, &str, &str)>,
    mut invoke: impl FnMut(&command::CommandSpec, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>), String>,
) -> Result<Produced, String> {
    let path = std::env::var("PATH").map_err(|error| error.to_string())?;
    let effective = endpoint.effective_config()?;
    let current = effective["schema_version"] == 5;
    let credentials = when_needed(current || effective["schema_version"] == 4, || {
        selection::input_profile_with(effective, false, &mut invoke)
            .map(|p| p.credential_environment)
    })?
    .unwrap_or_default();
    let names = effective["environment"]["inherit"]
        .as_array()
        .ok_or("invalid inherited environment")?;
    let (_, environment) = retained_shape::validate_entries(
        (names.iter(), serde_json::Map::new()),
        names.len(),
        |(mut names, mut environment)| {
            let key = names.next().ok_or("invalid inherited variable")?;
            let key = key.as_str().ok_or("invalid inherited variable")?;
            let v =
                capture_inherited_environment(credentials.contains(key), || {
                    match std::env::var(key) {
                        Ok(v) => Ok(Value::String(v)),
                        Err(std::env::VarError::NotPresent) => Ok(Value::Null),
                        Err(_) => Err(format!("E_INPUT_ENVIRONMENT: non-UTF8 value for {key}")),
                    }
                })
                .transpose()?
                .unwrap_or(Value::Null);
            environment.insert(key.into(), v);
            Ok::<_, String>((names, environment))
        },
    )?;
    let plan = selection::capture_plan_from(
        config,
        endpoint,
        scope,
        &path,
        &environment,
        release,
        baseline,
        &mut invoke,
    )?;
    let inputs = effective["environment"]["inputs"]
        .as_array()
        .ok_or("invalid registered inputs")?;
    let (_, files) = retained_shape::validate_entries(
        (inputs.iter(), serde_json::Map::new()),
        inputs.len(),
        |(mut rows, mut files)| {
            let input = rows.next().ok_or("invalid registered inputs")?;
            let id = input["id"].as_str().ok_or("invalid input id")?;
            let retained = when_needed(plan.required.contains(id), || {
                let retained = read_capture(root, effective, &plan, input, id)?;
                when_needed(
                    current || matches!(scope, selection::CaptureScope::Required(_)),
                    || {
                        composition::admit_imported_input(
                            retained["absent"] == true,
                            input["presence"].as_str(),
                            current || retained["sha256"] == input["sha256"],
                        )
                        .map_err(|error| format!("E_INPUT_READ: {error}: {id}"))
                    },
                )?;
                Ok(retained)
            })?;
            if let Some(record) = retained {
                files.insert(id.into(), record);
            }
            Ok::<_, String>((rows, files))
        },
    )?;
    // Recheck all Linux chains once after copying their terminal bytes.
    when_needed(!plan.system_aliases.is_empty(), || {
        let ids = plan.system_aliases.keys().cloned().collect();
        let rechecked = selection::capture_plan(
            config,
            endpoint,
            selection::CaptureScope::Required(&ids),
            &path,
            &environment,
            invoke,
        )?;
        files::admit_component(rechecked.system_aliases == plan.system_aliases, || {
            "E_INPUT_READ: system alias observation changed during capture".into()
        })
    })?;
    let mut snapshot = value!({"schema":plan.schema,"commit":commit,"config_path":config,"config_digest":wire::digest(effective)?,"environment":environment,"files":files});
    if let Some(selection) = plan.selection {
        snapshot["effective_config_path"] = value!(plan.effective_config);
        snapshot["selection"] = selection;
    }
    deliver_snapshot(
        snapshot,
        |snapshot| publish(root, output, snapshot),
        |snapshot| root.dependencies(output, &custody::blobs([snapshot])),
        |snapshot| Produced::new(root, output, snapshot),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary da5828ec1cefb493be6a2ba027e340010f69509bf400e3a7f59bf995a2d60ceb Bind the verified input source to native path resolution, file reads and identity observations.
fn read_capture(
    root: &Store,
    effective: &Value,
    plan: &selection::CapturePlan,
    input: &Value,
    id: &str,
) -> Result<Value, String> {
    let location = input["location"].as_str().ok_or("invalid input location")?;
    let installed = plan.installed_paths.get(id);
    let path = installed.cloned().unwrap_or_else(|| root.join(location));
    let source = capture_source(
        plan.system_aliases.get(id),
        plan.sdk_aliases.get(id),
        input.get("relative_to_sysroot").is_some(),
        effective["schema_version"].as_u64(),
    );
    match source {
        CaptureSource::System(observation) => {
            let mut stored = store_checked(
                root,
                Path::new(&observation.alias.resolved),
                Some((&observation.sha256, observation.length)),
            )
            .map_err(|error| format!("{location}: {error}"))?;
            stored["system_alias"] = value!(observation.alias);
            Ok(stored)
        }
        CaptureSource::Sdk(observation) => {
            let target = observation.alias.resolve(&observation.location)?;
            let mut stored = store_checked(
                root,
                &target,
                Some((&observation.sha256, observation.length)),
            )
            .map_err(|error| format!("{location}: {error}"))?;
            observation.alias.resolve(&observation.location)?;
            stored["sdk_alias"] = value!(observation.alias);
            Ok(stored)
        }
        CaptureSource::Sysroot => {
            let expected = (
                input["sha256"].as_str().ok_or("missing sysroot digest")?,
                input["length"].as_u64().ok_or("missing sysroot length")?,
            );
            let observed = observe_file(&path)?.ok_or_else(|| {
                format!(
                    "E_INPUT_READ: missing sysroot input: {id} ({})",
                    path.display()
                )
            })?;
            files::admit_component(
                blob_identity_matches(&observed.0, observed.1, expected.0, expected.1),
                || {
                    format!(
                        "E_INPUT_READ: sysroot input digest or length differs: {id} ({})",
                        path.display()
                    )
                },
            )?;
            store_checked(root, &path, Some(expected))
        }
        CaptureSource::Observed => {
            let identity = observe_file(&path)?;
            files::admit_component(
                installed_input_matches(
                    installed.is_some() && effective["schema_version"] != 5,
                    identity.as_ref().map(|(digest, _)| digest.as_str()),
                    input["sha256"].as_str(),
                ),
                || format!("E_INPUT_READ: installed tool digest or presence differs: {id}"),
            )?;
            let result = transfer_reference(identity, |identity| {
                let observed = store(root, &path)?;
                admit_transported_blob(
                    observed["sha256"].as_str(),
                    observed["length"].as_u64(),
                    &identity.0,
                    identity.1,
                )
                .map_err(|_| "E_INPUT_READ: input changed during capture")?;
                Ok(observed)
            })?;
            prefer(result, || Ok(value!({"absent":true})))
        }
        CaptureSource::Direct => store(root, &path),
    }
}

/// Transport reads references only after snapshot_shape has admitted every record.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 60c955cd7ccf633c1099b82a9724b4ed7fb51b07bbeb869be3df090a5b6b935c Project serde fields into the verified captured-reference decoder.
fn captured_blob<'a>(
    file: &'a Value,
    inline_error: &str,
) -> Result<Option<(&'a str, &'a str, u64)>, String> {
    captured_reference(
        file["absent"] == true,
        file["blob"].as_str(),
        file["sha256"].as_str(),
        file["length"].as_u64(),
        inline_error,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1cc43d90e0d44917e695c22173da430292699b53e67b2d2b5fb8351c627947b6 Read the retained snapshot and expose mutable serde records to verified first-error traversal.
fn transport(from: &Store, snapshot: &str, to: &Store) -> Result<Value, String> {
    from.retain(snapshot)?;
    let bytes = fs::read(state(from, snapshot)?).map_err(|e| e.to_string())?;
    let mut v = json(&bytes)?;
    snapshot_shape(&v)?;
    let files = v["files"]
        .as_object_mut()
        .ok_or("E_INPUT_SNAPSHOT: missing files")?;
    let count = files.len();
    let _ = retained_shape::validate_entries(files.iter_mut(), count, |mut rows| {
        let (id, record) = rows.next().ok_or("E_INPUT_SNAPSHOT: missing file")?;
        transport_file(from, record, to)
            .map_err(|error| snapshot::file_error(id, record, error))?;
        Ok::<_, String>(rows)
    })?;
    Ok(v)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2b298e53deb9c505a8505b0c074c6fa96f044c47018271dc56a441fd71545e74 Supply state paths, retention and file identities to verified transfer, reuse and fallback decisions.
fn transport_file(from: &Store, record: &mut Value, to: &Store) -> Result<(), String> {
    let source = captured_blob(
        record,
        "E_INPUT_BLOB: pair requires captured blob references",
    )?;
    let transferred = transfer_reference(source, |(blob, digest, length)| {
        from.retain(blob)?;
        let path = state(from, blob)?;
        // The snapshot already names a validated SHA-256 address. An unmanaged
        // store may read an existing blob without creating a temporary copy.
        let address = format!("{BLOB_DIRECTORY}/{digest}");
        let present = when_needed(!to.adopted(), || {
            state(to, &address)?.try_exists().map_err(|e| e.to_string())
        })?;
        let reuse = when_needed(present == Some(true), || {
            let (actual, size) = file_identity(&path)?;
            admit_transported_blob(Some(&actual), Some(size), digest, length)?;
            existing_blob(to, &address, digest, length)
        })?;
        prefer((reuse == Some(true)).then(|| Value::from(address)), || {
            let observed = store(to, &path)?;
            admit_transported_blob(
                observed["sha256"].as_str(),
                observed["length"].as_u64(),
                digest,
                length,
            )?;
            Ok(observed["blob"].clone())
        })
    })?;
    if let Some(blob) = transferred {
        record["blob"] = blob;
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 213d3497e7e1cad79634cd2bcc7501a2ae17510691ab643ff6977a6f7891faea Hold both live store capabilities and supply JSON publication and retention callbacks to the ordered pair transfer.
pub fn pair(
    root: &Path,
    base_root: &Path,
    base: &str,
    candidate_root: &Path,
    candidate: &str,
    output: &str,
) -> Result<Produced, String> {
    let ownership = Store::open(root)?;
    let root = &ownership;
    // Source capabilities survive both transports and the destination handoff.
    let base_root = Store::open(base_root)?;
    let candidate_root = Store::open(candidate_root)?;
    output_path(root, output)?;
    transport_pair(
        transport(&base_root, base, root),
        || transport(&candidate_root, candidate, root),
        |a, b| {
            deliver_snapshot(
                value!({"base":a,"candidate":b}),
                |v| publish(root, output, v),
                |v| root.dependencies(output, &custody::blobs([&v["base"], &v["candidate"]])),
                |v| Produced::new(root, output, v),
            )
        },
    )
}
#[cfg(not(verus_keep_ghost))]

// verus-boundary 08229bf0d1c0257ee190293418cf4e3d87c51f2ad85a39f97175f36a6a61426f Format the original OS bytes and UTC timestamp at the verified first invalid argument.
fn invalid_argument(i: usize, arg: &std::ffi::OsString) -> String {
    let message = "arguments must be valid UTF-8.";
    let timestamp = match time::OffsetDateTime::now_utc()
        .format(&time::format_description::well_known::Rfc3339)
    {
        Ok(timestamp) => timestamp,
        Err(error) => return error.to_string(),
    };
    value!({
        "schema": "chrono-log/v1", "timestamp": timestamp, "level": "error",
        "producer": "chrono-inputs", "event": "cli.invalid_argument",
        "message": message, "context": {}, "fields": {"target":"chrono"},
        "error": {"schema":"chrono-error/v1","error":{
            "type":"chrono_inputs::ArgumentError","code":"E_USAGE","message":message,
            "context":{"argument_bytes":arg.as_encoded_bytes(),"argument_index":i,"argv_index":i+1},
            "source":null
        }}
    })
    .to_string()
}

/// Decode operating-system arguments before the command parser sees any of them.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 28a6cafa13bf0bf96fe9b826984f3cbcf76ab000db39c60c06cb722b26b2fbc3 Adapt the OS UTF-8 conversion for the verified decoder before forwarding to the command parser.
pub fn run_os(root: &Path, args: &[std::ffi::OsString]) -> Result<String, String> {
    let decoded = decode_args(args, |arg| arg.to_str().map(str::to_owned))
        .map_err(|i| invalid_argument(i, &args[i]))?;
    run(root, &decoded)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a0fdf1d023d3556a6b207aa15584f9147186ef069a703c36d25dae65b7bc53fd Bind the parsed command to filesystem paths, retention queries, verified dispatch and JSON export.
pub fn run(cwd: &Path, args: &[String]) -> Result<String, String> {
    let command = match parse_input_command(args)? {
        InputAction::Version => return Ok(format!("chrono-inputs {}\n", env!("CARGO_PKG_VERSION"))),
        InputAction::Help => return Ok("chrono-inputs capture --host-root H --config P --commit OID --output P [--unit ID] [--release-toolchains DIR --base OID --candidate OID] [--report-consumer ID]\nchrono-inputs capture-delta --host-root H --config P --base OID --candidate OID --commit OID --output P [--scope collection | --unit ID] [--release-toolchains DIR] [--report-consumer ID]\nchrono-inputs pair --host-root H --base-snapshot P --candidate-snapshot P --output P [--base-root H] [--candidate-root H] [--report-consumer ID]\nchrono-inputs compose --host-root H --config P --base OID --candidate OID --manifest P --output P --receipt P [--report-consumer ID]\nFor a separate base checkout, pass --candidate-root ABSOLUTE --base B --candidate C --commit B to capture or capture-delta. Use capture for one checkout. Use capture-delta with the same commit pair at both endpoints.\nPair transports the originals. Compose verifies the manifest and writes a receipt.\nAdopted exports require --report-consumer and return chrono-input-export/v1. Release the consumer after use.\nSnapshots transport inputs. They do not establish a governance verdict.\nFor E_USAGE supply each option once with its value. Choose either --scope collection or --unit ID.\nEnglish: https://github.com/chrono-harness/chrono-harness-inputs/blob/dev/README.md\n中文: https://github.com/chrono-harness/chrono-harness-inputs/blob/dev/README.zh-CN.md\n".into()),
        InputAction::Command(command) => command,
    };
    let required = |key: &str| {
        command
            .required(key)
            .map_err(|missing| format!("E_USAGE: missing {}", missing.key))
    };
    let root = fs::canonicalize(cwd.join(required("--host-root")?)).map_err(|e| e.to_string())?;
    let consumer = command.option("--report-consumer");
    let output = required("--output")?;
    let primary = primary_export(command.kind, output, || required("--receipt"))?;
    let ownership = Store::open(&root)?;
    export_policy(
        consumer.map(|id| !id.trim().is_empty()),
        || ownership.accepts(output),
        || ownership.accepts(primary),
    )?;
    drop(ownership);
    let release = command.option("--release-toolchains").map(Path::new);
    let candidate_root = match command.kind {
        InputKind::Capture | InputKind::CaptureDelta => {
            command.option("--candidate-root").map(Path::new)
        }
        _ => None,
    };
    let check_release = release_scope(
        command.kind,
        release.is_some() || candidate_root.is_some(),
        command.option("--base").is_some(),
        command.option("--candidate").is_some(),
    )?;
    when_needed(check_release, || {
        let base = required("--base")?;
        let candidate = required("--candidate")?;
        wire::full_oid(base.as_bytes())?;
        wire::full_oid(candidate.as_bytes())?;
        release_base(base, candidate, required("--commit"))
    })?;
    let result = dispatch(
        command.kind,
        || {
            capture_selected_from(
                &root,
                required("--config")?,
                required("--commit")?,
                required("--output")?,
                &command
                    .option("--unit")
                    .map_or(Selection::All, |unit| Selection::Unit { unit: unit.into() }),
                release,
                candidate_root.zip(command.option("--candidate")),
            )
        },
        || {
            delta_capture::capture_selected_delta(
                &root,
                required("--config")?,
                required("--base")?,
                required("--candidate")?,
                required("--commit")?,
                output,
                selection::DeltaScope::from_options(
                    command.option("--scope"),
                    command.option("--unit"),
                )?,
                release,
                candidate_root,
            )
        },
        || {
            compose(
                &root,
                required("--config")?,
                required("--base")?,
                required("--candidate")?,
                required("--manifest")?,
                required("--output")?,
                required("--receipt")?,
            )
        },
        || {
            let location = |key: &str| -> Result<PathBuf, String> {
                match command.option(key) {
                    Some(p) => fs::canonicalize(cwd.join(p)).map_err(|e| e.to_string()),
                    None => Ok(root.clone()),
                }
            };
            pair(
                &root,
                &location("--base-root")?,
                required("--base-snapshot")?,
                &location("--candidate-root")?,
                required("--candidate-snapshot")?,
                required("--output")?,
            )
        },
    )?;
    let result = export(&result, consumer)?;
    Ok(serde_json::to_string_pretty(&result).map_err(|e| e.to_string())? + "\n")
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e3100b498471d4afe4a4aba946508b163c8e6136b54b0ea0e242671a8b959b4e Supply the live retention handle and JSON envelope to the verified export decision.
fn export(result: &Produced, consumer: Option<&str>) -> Result<Value, String> {
    deliver_export(
        consumer,
        |id| result.handoff(id),
        |declaration| value!({"schema":"chrono-input-export/v1","result":result.value,"report_consumer":declaration}),
        || result.value.clone(),
    )
}
