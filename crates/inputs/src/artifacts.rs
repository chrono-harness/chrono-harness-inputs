//! The caller owns a live retention process until it hands the result to its consumer.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) const STAGE_SUFFIX: usize = 16;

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

pub(crate) fn stage_suffix(s: &[u8]) -> (valid: bool)
    ensures valid == (s.len() == 16 && forall|i: int| 0 <= i < s.len() ==>
        (48 <= (#[trigger] s[i]) <= 57 || 65 <= s[i] <= 90 || 97 <= s[i] <= 122)),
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
    // verus-boundary 5bf57c33bb1153c386027e9a81444504bc6bac3260acfa68ad47670fcefa39e5 Spawn the retained-artifacts process and inherit the optional OS lease descriptor.
    fn open(root: &Path, directory: Option<&Workspace>) -> Result<Self, String> {
        use std::os::{fd::AsRawFd, unix::process::CommandExt};
        let mut command = Command::new("chrono-harness");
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
            .arg("retained-artifacts-v1")
            .current_dir(root)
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
pub fn exchange<T: DeserializeOwned>(
    input: &mut Option<impl Write>,
    output: &mut impl BufRead,
    request: &Value,
    wait: impl FnOnce() -> io::Result<ExitStatus>,
) -> Result<T, String> {
    let stdin = input.as_mut().ok_or("artifact producer has ended")?;
    serde_json::to_writer(&mut *stdin, request).map_err(|e| e.to_string())?;
    stdin
        .write_all(b"\n")
        .and_then(|()| stdin.flush())
        .map_err(|e| e.to_string())?;
    let mut response = String::new();
    let read = output
        .read_line(&mut response)
        .map(|count| (count, response))
        .map_err(|e| e.to_string());
    match artifact_response_line(read)? {
        Some(line) => serde_json::from_str::<Result<T, String>>(&line)
            .map_err(|e| format!("invalid artifact response: {e}"))?,
        None => {
            drop(input.take());
            Err(format!(
                "artifact producer ended before its response: {}",
                wait().map_err(|e| e.to_string())?
            ))
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Session {
    // verus-boundary a79c7ab664c47f2bfb14bf0bf2ec39a331ef4666199479da76853620038745e5 Close the producer pipe and join its OS process at teardown.
    fn drop(&mut self) {
        self.input.take();
        let _ = self.process.wait();
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) const STAGING: &str = ".chrono-harness/state/inputs/staging";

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

    fn owns(&self, root: &Path) -> io::Result<bool> {
        use std::os::unix::fs::MetadataExt;
        let held = self.lease.metadata()?;
        let current = fs::symlink_metadata(&self.path)?;
        Ok(same_stage(
            (held.dev(), held.ino()),
            (current.dev(), current.ino()),
            current.is_dir(),
            self.path.parent() == Some(root),
        ) && fs::canonicalize(root)? == root
            && owned_marker(
                fs::symlink_metadata(self.identity()?)
                    .ok()
                    .map(|m| (m.is_file(), m.nlink(), m.len())),
            ))
    }

    fn remove(&self, root: &Path) -> io::Result<()> {
        if !self.owns(root)? {
            return Err(io::Error::other("input staging directory identity changed"));
        }
        fs::remove_dir_all(&self.path)
    }

    fn reclaim(root: &Path, path: PathBuf) -> io::Result<()> {
        let Some(suffix) = path
            .file_name()
            .and_then(|s| s.to_str())
            .and_then(|s| s.strip_prefix("operation-"))
        else {
            return Ok(());
        };
        if !stage_suffix(suffix.as_bytes()) {
            return Ok(());
        }
        let lease = Self::directory(&path)?;
        match lease.try_lock() {
            Err(fs::TryLockError::WouldBlock) => return Ok(()),
            Err(fs::TryLockError::Error(error)) => return Err(error),
            Ok(()) => {}
        }
        let age = lease.metadata()?.modified()?.elapsed().ok();
        if stage_expired(age.map(|duration| duration.as_secs())) {
            Self { path, lease }.remove(root)?;
        }
        Ok(())
    }

    fn allocate(root: &Path) -> io::Result<Self> {
        use std::os::unix::fs::PermissionsExt;
        fs::create_dir_all(root)?;
        for entry in fs::read_dir(root)? {
            if let Err(error) = entry.and_then(|e| Self::reclaim(root, e.path())) {
                if error.kind() != io::ErrorKind::NotFound {
                    eprintln!("input staging retained under {}: {error}", root.display());
                }
            }
        }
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
    pub(crate) fn open(root: &Path) -> Result<Self, String> {
        let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
        let policy = super::no_symlink_parents(&root, ".chrono-harness/retention.json")?;
        let adopted = match fs::metadata(policy) {
            Ok(_) => true,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            Err(e) => return Err(e.to_string()),
        };
        Ok(Self {
            root,
            adopted,
            #[cfg(feature = "test-support")]
            responder: None,
            session: Rc::new(RefCell::new(None)),
            workspace: Rc::new(RefCell::new(None)),
        })
    }
    // verus-boundary 9870da659d622a0fcea04a76e2c54a6aae7c6759ec47529d40b601fa4d904468 Expose the retention file observation to callers.
    pub(crate) fn adopted(&self) -> bool {
        self.adopted
    }
    pub(crate) fn stage_directory(&self) -> Result<PathBuf, String> {
        let mut workspace = self.workspace.borrow_mut();
        let root = super::no_symlink_parents(self, STAGING)?;
        if workspace.is_none() {
            *workspace = Some(Workspace::allocate(&root).map_err(|e| e.to_string())?);
        }
        let allocated = workspace.as_ref().expect("allocated");
        if !allocated.owns(&root).map_err(|e| e.to_string())? {
            return Err("input staging directory identity changed".into());
        }
        Ok(allocated.path.clone())
    }
    pub(crate) fn release_stage(&self) -> Result<(), String> {
        if let Some(workspace) = self.workspace.borrow_mut().take() {
            workspace
                .remove(&super::no_symlink_parents(self, STAGING)?)
                .map_err(|e| format!("input staging {}: {e}", workspace.path.display()))?;
        }
        Ok(())
    }
    pub(crate) fn call<T: DeserializeOwned>(&self, request: Value) -> Result<T, String> {
        #[cfg(feature = "test-support")]
        if let Some(reply) = self.responder {
            return serde_json::from_value(reply(self, request)?).map_err(|e| e.to_string());
        }
        let mut guard = self.session.borrow_mut();
        if guard.is_none() {
            *guard = Some(Session::open(self, self.workspace.borrow().as_ref())?);
        }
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
