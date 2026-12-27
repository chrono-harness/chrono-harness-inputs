//! The caller owns a live retention process until it hands the result to its consumer.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) const STAGE_SUFFIX: usize = 16;

/// A cached handle is never replaced. A failed open leaves its slot empty.
pub(crate) fn ensure_open<T, F: FnOnce() -> Result<T, String>>(slot: &mut Option<T>, open: F)
    -> (out: Result<(), String>)
    requires old(slot).is_none() ==> open.requires(()),
    ensures match *old(slot) {
        Some(_) => *final(slot) == *old(slot) && out.is_ok(),
        None => match out {
            Ok(()) => *final(slot) matches Some(value) && open.ensures((), Ok::<T, String>(value)),
            Err(e) => final(slot).is_none() && open.ensures((), Err::<T, String>(e)),
        },
    },
{
    if slot.is_none() { *slot = Some(open()?); }
    Ok(())
}

pub(crate) fn retention_enabled<E>(policy: Result<(), (bool, E)>) -> (out: Result<bool, E>)
    ensures out == match policy {
        Ok(()) => Ok::<bool, E>(true),
        Err((true, _)) => Ok::<bool, E>(false),
        Err((false, e)) => Err::<bool, E>(e),
    },
{
    match policy {
        Ok(()) => Ok(true),
        Err((true, _)) => Ok(false),
        Err((false, e)) => Err(e),
    }
}

pub(crate) fn require_owner(owned: bool) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == owned,
        out matches Err(e) ==> e@ == "input staging directory identity changed"@,
{
    if owned { Ok(()) } else { Err("input staging directory identity changed") }
}

pub(crate) fn release_workspace<T, R: FnOnce(T) -> Result<(), String>>(
    lease: Option<T>, remove: R,
) -> (out: Result<(), String>)
    requires lease matches Some(t) ==> remove.requires((t,)),
    ensures match lease {
        Some(t) => remove.ensures((t,), out),
        None => out.is_ok(),
    },
{
    match lease { Some(t) => remove(t), None => Ok(()) }
}

/// A local store never invokes the retention producer. An adopted store must
/// propagate the selected call's actual reply, including producer failures.
pub(crate) fn retention_request<T, F: FnOnce() -> Result<T, String>>(
    adopted: bool, local: T, request: F,
) -> (reply: Result<T, String>)
    requires adopted ==> request.requires(()),
    ensures if adopted { request.ensures((), reply) } else { reply == Ok::<T, String>(local) },
{
    if adopted { request() } else { Ok(local) }
}

pub(crate) open spec fn valid_suffix(s: Seq<u8>) -> bool {
    s.len() == 16 && forall|i: int| 0 <= i < s.len() ==>
        (48 <= (#[trigger] s[i]) <= 57 || 65 <= s[i] <= 90 || 97 <= s[i] <= 122)
}

pub(crate) fn stage_suffix(s: &[u8]) -> (valid: bool)
    ensures valid == valid_suffix(s@),
{
    if s.len() != STAGE_SUFFIX { return false; }
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len(), s.len() == 16,
            forall|j: int| 0 <= j < i ==>
                (48 <= (#[trigger] s[j]) <= 57 || 65 <= s[j] <= 90 || 97 <= s[j] <= 122),
        decreases s.len() - i,
    {
        let b = s[i];
        if !((48 <= b && b <= 57) || (65 <= b && b <= 90) || (97 <= b && b <= 122)) {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn stage_expired(age_seconds: Option<u64>) -> (expired: bool)
    ensures expired == (age_seconds matches Some(age) && age >= 86400),
{
    match age_seconds { Some(age) => age >= 86400, None => false }
}

#[verifier::prophetic]
pub(crate) open spec fn reclaim_result<T, E, R: FnOnce(T) -> Result<(), E>>(
    locked: Result<Option<(T, Option<u64>)>, E>, remove: R, out: Result<(), E>,
) -> bool {
    match locked {
        Err(e) => out == Err::<(), E>(e),
        Ok(None) => out.is_ok(),
        Ok(Some((lease, age))) => if age matches Some(n) && n >= 86400 {
            remove.ensures((lease,), out)
        } else { out.is_ok() },
    }
}

pub(crate) fn reclaim_stage<T, E, L, R>(suffix: Option<&[u8]>, lock: L, remove: R)
    -> (out: Result<(), E>)
    where L: FnOnce() -> Result<Option<(T, Option<u64>)>, E>, R: FnOnce(T) -> Result<(), E>
    requires lock.requires(()), forall|lease: T| remove.requires((lease,)),
    ensures if suffix matches Some(s) && valid_suffix(s@) {
        exists|locked: Result<Option<(T, Option<u64>)>, E>| #[trigger] lock.ensures((), locked)
            && reclaim_result(locked, remove, out)
    } else { out.is_ok() },
{
    let Some(name) = suffix else { return Ok(()); };
    if !stage_suffix(name) { return Ok(()); }
    let locked = lock();
    let Some((lease, age)) = locked? else { return Ok(()); };
    if stage_expired(age) { remove(lease) } else { Ok(()) }
}

pub(crate) fn inspect_locked<T, E, F: FnOnce(T) -> Result<(T, Option<u64>), E>>(
    lease: T, lock: Result<(), Option<E>>, inspect: F,
) -> (out: Result<Option<(T, Option<u64>)>, E>)
    requires lock.is_ok() ==> inspect.requires((lease,)),
    ensures match lock {
        Err(None) => out == Ok::<Option<(T, Option<u64>)>, E>(None),
        Err(Some(e)) => out == Err::<Option<(T, Option<u64>)>, E>(e),
        Ok(()) => match out {
            Err(e) => inspect.ensures((lease,), Err::<(T, Option<u64>), E>(e)),
            Ok(Some(info)) => inspect.ensures((lease,), Ok::<(T, Option<u64>), E>(info)),
            Ok(None) => false,
        },
    },
{
    match lock {
        Err(None) => Ok(None),
        Err(Some(e)) => Err(e),
        Ok(()) => Ok(Some(inspect(lease)?)),
    }
}

pub(crate) fn reclaim_warning<E, F: FnOnce(E)>(observed: Result<(), (bool, E)>, warn: F)
    -> (warned: bool)
    requires observed matches Err((false, e)) ==> warn.requires((e,)),
    ensures match observed {
        Err((false, e)) => warned && warn.ensures((e,), ()),
        _ => !warned,
    },
{
    if let Err((false, e)) = observed { warn(e); true } else { false }
}

/// The adapter supplies a finite stream. The trace is ghost-only.
pub trait Entries<T> {
    spec fn observed(&self) -> Seq<T>;
    spec fn remaining(&self) -> nat;
    spec fn ended(&self) -> bool;

    fn pull(&mut self) -> (out: Option<T>)
        ensures match out {
            Some(item) => final(self).observed() == old(self).observed().push(item)
                && final(self).remaining() < old(self).remaining(),
            None => final(self).observed() == old(self).observed() && final(self).ended(),
        };
}

#[verifier::prophetic]
pub open spec fn recovered<T, E, R: Fn(T) -> Result<(), E>, M: Fn(&E) -> bool, W: Fn(E)>(
    entry: Result<T, E>, reclaim: R, missing: M, warn: W,
) -> bool {
    (entry matches Ok(t) && exists|r: Result<(), E>| #[trigger] reclaim.ensures((t,), r) && r.is_ok())
    || exists|e: E, absent: bool| (entry == Err::<T, E>(e)
        || (entry matches Ok(t) && reclaim.ensures((t,), Err::<(), E>(e))))
        && #[trigger] missing.ensures((&e,), absent)
        && (absent || warn.ensures((e,), ()))
}

pub fn recover_entries<T, E, I, R, M, W>(entries: &mut I, reclaim: R, missing: M, warn: W)
    where I: Entries<Result<T, E>>, R: Fn(T) -> Result<(), E>, M: Fn(&E) -> bool, W: Fn(E)
    requires
        forall|t: T| reclaim.requires((t,)),
        forall|e: &E| missing.requires((e,)),
        forall|e: E| warn.requires((e,)),
    ensures
        final(entries).ended(),
        final(entries).observed().take(old(entries).observed().len() as int) == old(entries).observed(),
        forall|i: int| old(entries).observed().len() <= i < final(entries).observed().len()
            ==> recovered(#[trigger] final(entries).observed()[i], reclaim, missing, warn),
{
    let ghost start = entries.observed().len() as int;
    assert(entries.observed().take(start) =~= entries.observed());
    loop
        invariant
            start == old(entries).observed().len(), start <= entries.observed().len(),
            entries.observed().take(start) == old(entries).observed(),
            forall|i: int| start <= i < entries.observed().len()
                ==> recovered(#[trigger] entries.observed()[i], reclaim, missing, warn),
            forall|t: T| reclaim.requires((t,)),
            forall|e: &E| missing.requires((e,)),
            forall|e: E| warn.requires((e,)),
        decreases entries.remaining(),
    {
        let ghost prior = entries.observed();
        let Some(entry) = entries.pull() else { return; };
        assert(entries.observed().take(start) =~= prior.take(start));
        let result = match entry { Ok(t) => reclaim(t), Err(e) => Err(e) };
        if let Err(e) = result {
            let absent = missing(&e);
            reclaim_warning(Err((absent, e)), |error: E|
                ensures warn.ensures((error,), ()),
                { warn(error); }
            );
        }
        assert(recovered(entry, reclaim, missing, warn));
    }
}

/// Reject a replacement before following the owner marker. The adapter supplies
/// the held and observed (device, inode) pairs from the OS.
pub(crate) fn same_stage(held: (u64, u64), current: (u64, u64), directory: bool, parent: bool)
    -> (same: bool)
    ensures same == (directory && parent && current == held),
{
    directory && parent && current.0 == held.0 && current.1 == held.1
}

pub(crate) fn owned_marker(observed: Option<(bool, u64, u64)>) -> (valid: bool)
    ensures valid == (observed == Some((true, 1u64, 0u64))),
{
    matches!(observed, Some((true, 1, 0)))
}

pub(crate) fn inspect_stage<E, C, M>(same: bool, canonical: C, marker: M) -> (out: Result<bool, E>)
    where C: FnOnce() -> Result<bool, E>, M: FnOnce() -> Result<Option<(bool, u64, u64)>, E>
    requires same ==> canonical.requires(()),
        same && canonical.ensures((), Ok::<bool, E>(true)) ==> marker.requires(()),
    ensures if !same { out == Ok::<bool, E>(false) } else {
        (canonical.ensures((), Ok::<bool, E>(false)) && out == Ok::<bool, E>(false))
        || (out matches Err(e) && canonical.ensures((), Err::<bool, E>(e)))
        || (canonical.ensures((), Ok::<bool, E>(true)) &&
            exists|r: Result<Option<(bool, u64, u64)>, E>| #[trigger] marker.ensures((), r)
                && out == match r {
                    Err(e) => Err::<bool, E>(e),
                    Ok(info) => Ok::<bool, E>(info == Some((true, 1u64, 0u64))),
                })
    },
{
    if !same || !canonical()? { return Ok(false); }
    let info = marker();
    Ok(owned_marker(info?))
}

/// The encoder and delimiter writer pass the same pipe forward. A failed
/// request must not consume the next response from the shared session.
pub(crate) fn request_line<W, T, E, N, F, R>(
    pipe: Option<W>, encode: E, delimit: N, flush: F, read: R,
) -> (out: Result<T, String>)
    where E: FnOnce(W) -> Result<W, String>, N: FnOnce(W, u8) -> Result<W, String>,
          F: FnOnce(W) -> Result<(), String>, R: FnOnce() -> Result<T, String>
    requires
        pipe matches Some(w) ==> encode.requires((w,)),
        forall|w: W| delimit.requires((w, 10u8)),
        forall|w: W| flush.requires((w,)),
        read.requires(()),
    ensures match pipe {
        None => out matches Err(e) && e@ == "artifact producer has ended"@,
        Some(w) =>
            (out matches Err(e) && encode.ensures((w,), Err::<W, String>(e)))
            || exists|body: W| #[trigger] encode.ensures((w,), Ok::<W, String>(body)) && (
                (out matches Err(e) && delimit.ensures((body, 10u8), Err::<W, String>(e)))
                || exists|line: W| #[trigger] delimit.ensures((body, 10u8), Ok::<W, String>(line)) && (
                    (out matches Err(e) && flush.ensures((line,), Err::<(), String>(e)))
                    || (flush.ensures((line,), Ok::<(), String>(())) && read.ensures((), out))
                )
            ),
    },
{
    let Some(w) = pipe else { return Err("artifact producer has ended".to_string()); };
    let body = encode(w)?;
    let line = delimit(body, 10)?;
    flush(line)?;
    read()
}

/// A waiting producer needs EOF on its request stream, even after an error.
pub(crate) fn close_and_wait<W, T, C: FnOnce(W), J: FnOnce() -> T>(
    input: W, close: C, wait: J,
) -> (out: T)
    requires close.requires((input,)), wait.requires(()),
    ensures close.ensures((input,), ()), wait.ensures((), out),
{
    close(input);
    wait()
}

/// A completed line belongs to the decoder. EOF belongs to the producer's exit report.
pub fn artifact_response_line<T>(read: Result<(usize, T), String>) -> (out: Result<Option<T>, String>)
    ensures match read {
        Err(error) => out == Err::<Option<T>, String>(error),
        Ok((count, line)) => if count == 0 { out == Ok::<Option<T>, String>(None) }
            else { out == Ok::<Option<T>, String>(Some(line)) },
    },
{
    match read {
        Err(error) => Err(error),
        Ok((0, _)) => Ok(None),
        Ok((_, line)) => Ok(Some(line)),
    }
}

pub(crate) fn decode_response<T, D: FnOnce(String) -> Result<T, String>, E: FnOnce() -> String>(
    read: Result<(usize, String), String>, decode: D, ended: E,
) -> (out: Result<T, String>)
    requires match read {
        Err(_) => true,
        Ok((n, line)) => if n == 0 { ended.requires(()) } else { decode.requires((line,)) },
    },
    ensures match read {
        Err(e) => out == Err::<T, String>(e),
        Ok((n, line)) => if n == 0 { out matches Err(e) && ended.ensures((), e) }
            else { decode.ensures((line,), out) },
    },
{
    match artifact_response_line(read)? {
        Some(line) => decode(line),
        None => Err(ended()),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use serde::de::DeserializeOwned;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::RefCell,
    fs,
    io::{self, BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, ExitStatus, Stdio},
    rc::Rc,
};

#[cfg(not(verus_keep_ghost))]
struct Session {
    process: Child,
    input: Option<ChildStdin>,
    output: BufReader<ChildStdout>,
}
#[cfg(not(verus_keep_ghost))]
impl Session {
    // verus-boundary b101c22097e3f8632bd700d63e658e8c2a1c26434a268747922f9ee01229c71c Spawn the retained-artifacts process and inherit the optional OS lease descriptor.
    fn open(root: &Path, directory: Option<&Workspace>) -> Result<Self, String> {
        use std::os::{fd::AsRawFd, unix::process::CommandExt};
        let mut command = Command::new("chrono-harness");
        command
            .env_remove(chrono_bulk::ENV)
            .arg("retained-artifacts-v1")
            .current_dir(root);
        #[cfg(feature = "test-support")]
        if let Some(mock) = crate::test_support::ARTIFACT_COMMAND.get() {
            command = mock(&command, directory.map(|d| d.lease.as_raw_fd()));
        }
        if let Some(directory) = directory {
            let descriptor = directory.lease.as_raw_fd();
            // SAFETY: fcntl is async-signal-safe. Only the child inherits the live
            // directory lease while completing a copy after an interrupted caller.
            unsafe {
                command.pre_exec(move || {
                    if libc::fcntl(descriptor, libc::F_SETFD, 0) == -1 {
                        return Err(io::Error::last_os_error());
                    }
                    Ok(())
                });
            }
        }
        let mut process = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("chrono-harness retained-artifacts-v1: {e}"))?;
        let input = process.stdin.take();
        let output = BufReader::new(process.stdout.take().expect("piped stdout"));
        Ok(Self {
            process,
            input,
            output,
        })
    }
    // verus-boundary 01a1de820353ae774f8d7b926edc78aae9c27f0ddcf676c910e59ff9247618ad Pass the producer pipes and wait handle to the wire exchange.
    fn call<T: DeserializeOwned>(&mut self, request: Value) -> Result<T, String> {
        exchange(&mut self.input, &mut self.output, &request, || {
            self.process.wait()
        })
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b515838f8a5c9d05db850c5e3ac2681830cc1481acdbbb9e9169235288491610 Bind the JSON encoder and buffered pipe I/O to the verified request sequence.
pub(crate) fn json_line(
    input: Option<&mut impl Write>,
    output: &mut impl BufRead,
    request: &Value,
) -> Result<(usize, String), String> {
    request_line(
        input,
        |pipe| {
            serde_json::to_writer(&mut *pipe, request).map_err(|e| e.to_string())?;
            Ok(pipe)
        },
        |pipe, byte| {
            pipe.write_all(&[byte]).map_err(|e| e.to_string())?;
            Ok(pipe)
        },
        |pipe| pipe.flush().map_err(|e| e.to_string()),
        || {
            let mut response = String::new();
            output
                .read_line(&mut response)
                .map(|count| (count, response))
                .map_err(|e| e.to_string())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1c59c63b81f058802a17ca3bee5b8bd2fe958701460c384ab168d32f77b17d27 Bind artifact replies to serde and close the producer pipe on EOF.
pub fn exchange<T: DeserializeOwned>(
    input: &mut Option<impl Write>,
    output: &mut impl BufRead,
    request: &Value,
    wait: impl FnOnce() -> io::Result<ExitStatus>,
) -> Result<T, String> {
    decode_response(
        json_line(input.as_mut(), output, request),
        |line| {
            serde_json::from_str::<Result<T, String>>(&line)
                .map_err(|e| format!("invalid artifact response: {e}"))?
        },
        || {
            close_and_wait(input.take(), drop, wait).map_or_else(
                |e| e.to_string(),
                |status| format!("artifact producer ended before its response: {status}"),
            )
        },
    )
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Session {
    // verus-boundary 34574b526d6816606053301099091e8c696384a5902eb2963680025bc90689c7 Close the producer pipe and join its OS process at teardown.
    fn drop(&mut self) {
        let _ = close_and_wait(self.input.take(), drop, || self.process.wait());
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) const STAGING: &str = ".chrono-harness/state/inputs/staging";

#[cfg(not(verus_keep_ghost))]
impl<T, I: Iterator<Item = T>> Entries<T> for I {
    // verus-boundary 548cf2af587139ef44c7914c64ba3c2445918980ec83ad90bab3504b09c2e968 Observe one item or EOF from a finite directory or JSON iterator.
    fn pull(&mut self) -> Option<T> {
        self.next()
    }
}

#[cfg(not(verus_keep_ghost))]
struct Workspace {
    path: PathBuf,
    lease: fs::File,
}

#[cfg(not(verus_keep_ghost))]
impl Workspace {
    // verus-boundary cbbaea463e9c4db6b25e3fa415c2b114c443aeaf0466f98b86d462cfe10301db Open a directory descriptor with the platform no-follow flag.
    fn directory(path: &Path) -> io::Result<fs::File> {
        use std::os::unix::fs::OpenOptionsExt;
        fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
            .open(path)
    }

    // verus-boundary 320f7260df3c4c93b4316ba272b5d31187fa92ad8100e32ca73a95cc4acdf876 Read device and inode from the leased descriptor to format its marker address.
    fn identity(&self) -> io::Result<PathBuf> {
        use std::os::unix::fs::MetadataExt;
        let held = self.lease.metadata()?;
        Ok(self
            .path
            .join(format!(".inputs-owner-{}-{}", held.dev(), held.ino())))
    }

    // verus-boundary 2d38960ff90669a0d8bf37dc934f3cc489a0707ad83f7bf5c472fbc918a0b403 Observe descriptor identity, canonical path and marker metadata for the verified ownership check.
    fn owns(&self, root: &Path) -> io::Result<bool> {
        use std::os::unix::fs::MetadataExt;
        let held = self.lease.metadata()?;
        let current = fs::symlink_metadata(&self.path)?;
        let same = same_stage(
            (held.dev(), held.ino()),
            (current.dev(), current.ino()),
            current.is_dir(),
            self.path.parent() == Some(root),
        );
        inspect_stage(
            same,
            || Ok(fs::canonicalize(root)? == root),
            || {
                Ok(fs::symlink_metadata(self.identity()?)
                    .ok()
                    .map(|m| (m.is_file(), m.nlink(), m.len())))
            },
        )
    }

    // verus-boundary c2c1925a731cb9cfd193ef56ccea02cb0ccb197971c8e0123294f05b915cc5fd Issue the OS directory removal after the verified owner check.
    fn remove(&self, root: &Path) -> io::Result<()> {
        require_owner(self.owns(root)?).map_err(io::Error::other)?;
        fs::remove_dir_all(&self.path)
    }

    // verus-boundary 7b02ac19023e3bf43b5bb09f79f4be75106615d9d71ece6b29d6667252159d9b Supply the OS lock result, descriptor age and removal callback to the verified recovery policy.
    fn reclaim(root: &Path, path: PathBuf) -> io::Result<()> {
        let suffix = path
            .file_name()
            .and_then(|s| s.to_str())
            .and_then(|s| s.strip_prefix("operation-"))
            .map(str::as_bytes);
        reclaim_stage(
            suffix,
            || {
                let lease = Self::directory(&path)?;
                let lock = lease.try_lock().map_err(|error| match error {
                    fs::TryLockError::WouldBlock => None,
                    fs::TryLockError::Error(error) => Some(error),
                });
                inspect_locked(lease, lock, |lease| {
                    let age = lease.metadata()?.modified()?.elapsed().ok();
                    Ok((lease, age.map(|duration| duration.as_secs())))
                })
            },
            |lease| {
                Self {
                    path: path.clone(),
                    lease,
                }
                .remove(root)
            },
        )
    }

    // verus-boundary a05e80e82455920b8baa3b91449cfd4b4f7617af68e676f48f73352ae2d96aa3 Supply read_dir, NotFound and diagnostic callbacks to recover_entries before acquiring a private directory and marker.
    fn allocate(root: &Path) -> io::Result<Self> {
        use std::os::unix::fs::PermissionsExt;
        fs::create_dir_all(root)?;
        recover_entries(
            &mut fs::read_dir(root)?,
            |entry: fs::DirEntry| Self::reclaim(root, entry.path()),
            |e: &io::Error| e.kind() == io::ErrorKind::NotFound,
            |error| eprintln!("input staging retained under {}: {error}", root.display()),
        );
        let tmp = tempfile::Builder::new()
            .prefix("operation-")
            .rand_bytes(STAGE_SUFFIX)
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir_in(root)?;
        let lease = Self::directory(tmp.path())?;
        lease.try_lock()?;
        let workspace = Self {
            path: tmp.path().to_owned(),
            lease,
        };
        fs::File::create_new(workspace.identity()?)?;
        tmp.keep();
        Ok(workspace)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Workspace {
    // verus-boundary b291cca8798092e1d80bc8f490f70944c96c456569bb2e3fea9ac62ef2d027ca Update the lease timestamp through the OS on final release.
    fn drop(&mut self) {
        // A successful operation already removed its directory. Keep a failed
        // operation's diagnostics through a full window from the last writer.
        let _ = self.lease.set_modified(std::time::SystemTime::now());
    }
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone)]
pub(crate) struct Store {
    root: PathBuf,
    adopted: bool,
    #[cfg(feature = "test-support")]
    pub(crate) responder: Option<fn(&Path, Value) -> Result<Value, String>>,
    session: Rc<RefCell<Option<Session>>>,
    workspace: Rc<RefCell<Option<Workspace>>>,
}
#[cfg(not(verus_keep_ghost))]
impl std::ops::Deref for Store {
    type Target = Path;
    // verus-boundary a99f6ac49aa767b997c9827e2c77af1151605360ddc44dc50725f67ef2216427 Expose the native root path to filesystem calls.
    fn deref(&self) -> &Path {
        &self.root
    }
}
#[cfg(not(verus_keep_ghost))]
impl Store {
    // verus-boundary f9192ccde5f5e3f635177677a1f374db91a89bb81d65dfc6e0d4cd41ddda5307 Read the canonical root and policy metadata and initialize empty OS handles.
    pub(crate) fn open(root: &Path) -> Result<Self, String> {
        let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
        let policy = super::no_symlink_parents(&root, ".chrono-harness/retention.json")?;
        let adopted = retention_enabled(
            fs::metadata(policy)
                .map(|_| ())
                .map_err(|e| (e.kind() == io::ErrorKind::NotFound, e)),
        )
        .map_err(|e| e.to_string())?;
        Ok(Self {
            root,
            adopted,
            #[cfg(feature = "test-support")]
            responder: crate::test_support::ARTIFACT_REPLY.get(),
            session: Rc::new(RefCell::new(None)),
            workspace: Rc::new(RefCell::new(None)),
        })
    }
    // verus-boundary 9870da659d622a0fcea04a76e2c54a6aae7c6759ec47529d40b601fa4d904468 Expose the retention file observation to callers.
    pub(crate) fn adopted(&self) -> bool {
        self.adopted
    }
    // verus-boundary 0c5970c4f8248ef3a06c46e9c111c4b880006402c2221be4752d517da9f57449 Bind allocation and identity observations to the shared directory handle.
    pub(crate) fn stage_directory(&self) -> Result<PathBuf, String> {
        let mut workspace = self.workspace.borrow_mut();
        let root = super::no_symlink_parents(self, STAGING)?;
        ensure_open(&mut workspace, || {
            Workspace::allocate(&root).map_err(|e| e.to_string())
        })?;
        let allocated = workspace.as_ref().expect("allocated");
        require_owner(allocated.owns(&root).map_err(|e| e.to_string())?)?;
        Ok(allocated.path.clone())
    }
    // verus-boundary ff42d106332b4b3afa67f3be2654e0485b43c7d58b6b2869d0566489f8dcf7c1 Take the stored lease and supply its OS removal callback to release_workspace.
    pub(crate) fn release_stage(&self) -> Result<(), String> {
        release_workspace(self.workspace.borrow_mut().take(), |workspace| {
            workspace
                .remove(&super::no_symlink_parents(self, STAGING)?)
                .map_err(|e| format!("input staging {}: {e}", workspace.path.display()))
        })
    }
    // verus-boundary 10f108cd70ee56d7b478c9a75a5d63c604865c01452dcae38c648978b53ce3b2 Send JSON on the cached producer session or its test-only responder.
    pub(crate) fn call<T: DeserializeOwned>(&self, request: Value) -> Result<T, String> {
        #[cfg(feature = "test-support")]
        if let Some(reply) = self.responder {
            return serde_json::from_value(reply(self, request)?).map_err(|e| e.to_string());
        }
        let mut guard = self.session.borrow_mut();
        ensure_open(&mut guard, || {
            Session::open(self, self.workspace.borrow().as_ref())
        })?;
        guard.as_mut().expect("opened session").call(request)
    }
    // verus-boundary 2e574871fda7b1dd972fad80120a341698e2326fcc190744585bd7ff83c8facb Encode the full-original acceptance query for the retention process.
    pub(crate) fn accepts(&self, path: &str) -> Result<bool, String> {
        retention_request(self.adopted, false, || {
            self.call(json!({"operation":"accepts","producer":"full-original","path":path}))
        })
    }
    // verus-boundary b8b8fde002a14973aa1c419ba84ba040d6e997aa3b1082d78abc3262a474c8a3 Send the retained path as a retain-read JSON request.
    pub(crate) fn retain(&self, path: &str) -> Result<(), String> {
        retention_request(self.adopted, (), || {
            self.call(json!({"operation":"retain-read","path":path}))
        })
    }
    // verus-boundary 9712308fb863093ad9dc94e321f58faf2d43c2018460991ef4f20404cfaaf5b5 Serialize the output and its original paths for the retention process.
    pub(crate) fn dependencies(&self, path: &str, originals: &[String]) -> Result<(), String> {
        retention_request(self.adopted, (), || {
            self.call(json!({"operation":"dependencies","path":path,"originals":originals}))
        })
    }
    // verus-boundary 2defcd5ea1951572a40846f279a6b7b832c2cc6502db7ffa93d082207c6e59b9 Encode UTF-8 text and the producer outcome for publication.
    pub(crate) fn publish_text(
        &self,
        path: &str,
        bytes: &[u8],
        outcome: Value,
    ) -> Result<bool, String> {
        retention_request(self.adopted, false, || {
            self.call(json!({"operation":"publish-text","producer":"full-original","path":path,"text":std::str::from_utf8(bytes).map_err(|e|e.to_string())?,"outcome":outcome}))
        })
    }
    // verus-boundary 8790ac196c9760c2ff8f0337b7605dc1b8a3c8fab9ace9a5a8c218297a4028ec Serialize the staged file path, identity and outcome for publication.
    pub(crate) fn publish_file(
        &self,
        path: &str,
        source: &Path,
        digest: &str,
        length: u64,
        outcome: Value,
    ) -> Result<bool, String> {
        retention_request(self.adopted, false, || {
            self.call(json!({"operation":"publish-file","producer":"full-original","path":path,"source":source,"sha256":digest,"length":length,"outcome":outcome}))
        })
    }
}
