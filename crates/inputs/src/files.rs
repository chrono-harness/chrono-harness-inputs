//! On-disk file identities and relative addresses used by input snapshots.
#[cfg(not(verus_keep_ghost))]
use std::fmt::Write as _;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn copied_length(previous: u64, count: u64) -> (total: Option<u64>)
    ensures match total {
        Some(size) => size as int == previous as int + count as int,
        None => previous as int + count as int > u64::MAX,
    },
{
    previous.checked_add(count)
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
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5c56999b3034e85f5f49cbe46859920b356f9781b027c9565e5488ddc31be8c4 Format SHA-256 output as a lowercase hex string via the standard formatter.
fn digest_text(digest: [u8; 32]) -> String {
    let mut text = String::with_capacity(64);
    for byte in digest {
        write!(text, "{byte:02x}").expect("writing to a String is infallible");
    }
    text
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
pub(crate) fn reserve_payload(file: &fs::File, length: u64) -> Result<(), String> {
    use std::os::fd::AsRawFd;
    let Some(size) = reservation_size(length)? else {
        return Ok(());
    };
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
    let result = unsafe { libc::fallocate(file.as_raw_fd(), libc::FALLOC_FL_KEEP_SIZE, 0, size) };
    if result != 0 {
        return Err(failed(std::io::Error::last_os_error()));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub fn clone_unavailable(error: &std::io::Error) -> bool {
    matches!(
        error.raw_os_error(),
        Some(libc::EXDEV | libc::ENOTSUP | libc::ENOSYS | libc::ENOTTY)
    ) || error.raw_os_error() == Some(libc::EOPNOTSUPP)
        || (cfg!(target_os = "linux") && error.raw_os_error() == Some(libc::EINVAL))
}

#[cfg(all(not(verus_keep_ghost), target_os = "macos"))]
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
    if rc != 0 {
        return Err(std::io::Error::last_os_error());
    }
    let file = fs::File::open(directory.join("bytes"))?;
    file.set_permissions(fs::Permissions::from_mode(0o600))?;
    // clonefile also copies extended attributes. Snapshots contain only data.
    let fd = file.as_raw_fd();
    // SAFETY: a zero-sized request returns the required size.
    let size = unsafe { libc::flistxattr(fd, std::ptr::null_mut(), 0, 0) };
    if size < 0 {
        return Err(std::io::Error::last_os_error());
    }
    if size > 0 {
        let mut attrs = vec![0u8; size as usize];
        // SAFETY: the buffer is writable up to the length passed.
        let count = unsafe { libc::flistxattr(fd, attrs.as_mut_ptr().cast(), attrs.len(), 0) };
        if count < 0 {
            return Err(std::io::Error::last_os_error());
        }
        for key in attrs[..count as usize].split_inclusive(|b| *b == 0) {
            let name = std::ffi::CStr::from_bytes_with_nul(key).map_err(std::io::Error::other)?;
            // SAFETY: name is NUL-terminated, and fd belongs to the clone only.
            if unsafe { libc::fremovexattr(fd, name.as_ptr(), 0) } != 0 {
                return Err(std::io::Error::last_os_error());
            }
        }
    }
    Ok(file)
}

#[cfg(all(not(verus_keep_ghost), target_os = "linux"))]
// verus-boundary 9681191e1d497a63dacfb73bedf17040bdd5387031fdec6d6e0c2a0452500cbf Open the private file and issue Linux FICLONE with the source descriptor.
fn clone_linux(source: &fs::File, directory: &Path) -> std::io::Result<fs::File> {
    use std::os::{fd::AsRawFd, unix::fs::OpenOptionsExt};
    let file = fs::OpenOptions::new()
        .create_new(true)
        .read(true)
        .write(true)
        .mode(0o600)
        .open(directory.join("bytes"))?;
    // SAFETY: FICLONE takes two open file descriptors, no pointer arguments.
    if unsafe { libc::ioctl(file.as_raw_fd(), libc::FICLONE, source.as_raw_fd()) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(file)
}

#[cfg(all(not(verus_keep_ghost), any(target_os = "macos", target_os = "linux")))]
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
    match cloned {
        Ok(file) => Ok(Some((dir, file))),
        Err(error) if clone_unavailable(&error) => Ok(None),
        Err(error) => Err(error),
    }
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
pub fn is_digest(s: &str) -> bool {
    crate::retained_shape::valid_identity(s.as_bytes(), crate::retained_shape::IdentityKind::Digest)
}
#[cfg(not(verus_keep_ghost))]
pub fn full_oid(s: &str) -> Result<(), String> {
    if crate::retained_shape::valid_identity(
        s.as_bytes(),
        crate::retained_shape::IdentityKind::Commit,
    ) {
        Ok(())
    } else {
        Err("expected full nonzero lowercase commit OID".into())
    }
}
#[cfg(not(verus_keep_ghost))]
pub fn relative_path(value: &str) -> Result<(), String> {
    if value.is_empty()
        || value.starts_with('/')
        || value == "."
        || value.starts_with("./")
        || value.contains(['\0', '\n', '\r', '\\'])
        || value.split('/').any(|part| part == "..")
    {
        return Err(format!("invalid relative path: {value:?}"));
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
pub fn valid_host_state_path(value: &str) -> bool {
    value
        .strip_prefix(".chrono-harness/state/")
        .is_some_and(|tail| !tail.is_empty())
        && relative_path(value).is_ok()
}
#[cfg(not(verus_keep_ghost))]
pub fn no_symlink_parents(root: &Path, relative: &str) -> Result<PathBuf, String> {
    relative_path(relative)?;
    let mut path = root.to_path_buf();
    for component in Path::new(relative).components() {
        path.push(component);
        match fs::symlink_metadata(&path) {
            Ok(m) if m.file_type().is_symlink() => {
                return Err(format!("symlink path is not allowed: {}", path.display()));
            }
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(e.to_string()),
        }
    }
    Ok(path)
}
#[cfg(not(verus_keep_ghost))]
pub fn copy_hashed(mut input: impl Read, mut output: impl Write) -> Result<(String, u64), String> {
    let mut hash = Sha256::new();
    let mut length = 0u64;
    let mut buffer = [0u8; 64 * 1024];
    loop {
        let count = input.read(&mut buffer).map_err(|e| e.to_string())?;
        if count == 0 {
            break;
        }
        output
            .write_all(&buffer[..count])
            .map_err(|e| e.to_string())?;
        hash.update(&buffer[..count]);
        length = copied_length(length, count as u64).ok_or("file length overflow")?;
    }
    Ok((digest_text(hash.finalize().into()), length))
}
#[cfg(not(verus_keep_ghost))]
pub fn file_identity(path: &Path) -> Result<(String, u64), String> {
    let input = fs::File::open(path).map_err(|e| e.to_string())?;
    if !input.metadata().map_err(|e| e.to_string())?.is_file() {
        return Err(format!("not a regular input file: {}", path.display()));
    }
    copy_hashed(input, std::io::sink())
}
#[cfg(not(verus_keep_ghost))]
pub fn observe_file(path: &Path) -> Result<Option<(String, u64)>, String> {
    let mut prefix = PathBuf::new();
    for component in path.components() {
        if !matches!(
            component,
            std::path::Component::RootDir
                | std::path::Component::Prefix(_)
                | std::path::Component::Normal(_)
        ) {
            return Err(format!(
                "E_INPUT_PATH: non-normal input path: {}",
                path.display()
            ));
        }
        prefix.push(component);
        match fs::symlink_metadata(&prefix) {
            Ok(m) if m.file_type().is_symlink() => {
                return Err(format!("E_INPUT_PATH: symlink input: {}", prefix.display()));
            }
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(format!("E_INPUT_PATH: {}: {e}", prefix.display())),
        }
    }
    let metadata = fs::symlink_metadata(path)
        .map(|entry| entry.is_file())
        .map_err(|error| (error.kind() == std::io::ErrorKind::NotFound, error));
    match classify_file_observation(metadata) {
        FileObservation::Read => file_identity(path).map(Some),
        FileObservation::Absent => Ok(None),
        FileObservation::NonRegular => Err(format!("not a regular input file: {}", path.display())),
        FileObservation::Failed(error) => Err(format!("E_INPUT_PATH: {}: {error}", path.display())),
    }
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
fn absolute_normal(path: &str) -> bool {
    path.strip_prefix('/').is_some_and(|tail| {
        relative_path(tail).is_ok() && tail.split('/').all(|part| !matches!(part, "" | "."))
    })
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
    pub(crate) fn validate(&self, platform: Option<&str>) -> Result<(), String> {
        if platform != Some("linux-x86_64")
            || platform != Some(self.platform.as_str())
            || !absolute_normal(&self.resolved)
            || self.links.is_empty()
            || self.links.len() > 40
            || self.links.iter().any(|link| {
                !absolute_normal(&link.path) || {
                    let target = link.target.strip_prefix('/').unwrap_or(&link.target);
                    target.split('/').any(|name| {
                        name.is_empty()
                            || (name != ".." && (name == "." || relative_path(name).is_err()))
                    })
                }
            })
        {
            return Err(format!(
                "E_INPUT_PATH: invalid system alias at {}",
                self.resolved
            ));
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
impl SdkAlias {
    pub(crate) fn validate(&self, platform: Option<&str>) -> Result<(), String> {
        if platform != Some(&self.platform)
            || !matches!(self.platform.as_str(), "macos-aarch64" | "macos-x86_64")
        {
            return Err(format!(
                "E_INPUT_PATH: SDK platform mismatch at {}: declared {}, selected {}",
                self.sdk_root,
                self.platform,
                platform.unwrap_or("<none>")
            ));
        }
        if !absolute_normal(&self.sdk_root)
            || !self.sdk_root.ends_with(".sdk")
            || !absolute_normal(&self.resolved)
            || self.links.is_empty()
            || self.links.iter().any(|link| {
                !absolute_normal(&link.path)
                    || relative_path(&link.target).is_err()
                    || link.target.contains('/')
            })
        {
            return Err(format!(
                "E_INPUT_PATH: invalid SDK alias declaration at {}",
                self.sdk_root
            ));
        }
        Ok(())
    }

    /// Compare a physical observation with either a fixed or an SDK-relative declaration.
    /// The SDKs directory is the only part that may vary in a portable declaration.
    pub fn matches_declaration(&self, declared: &Self, location: &str) -> bool {
        let root = Path::new(&self.sdk_root);
        let logical = Path::new(location);
        if declared.sdk_root.starts_with('/') {
            return self == declared
                && logical.starts_with(root)
                && logical != root
                && absolute_normal(location);
        }

        let Some(parent) = root.parent() else {
            return false;
        };
        let relative = |physical: &str, expected: &str| {
            Path::new(physical)
                .strip_prefix(parent)
                .ok()
                .and_then(Path::to_str)
                == Some(expected)
        };
        self.platform == declared.platform
            && relative(&self.sdk_root, &declared.sdk_root)
            && relative(&self.resolved, &declared.resolved)
            && self.links.len() == declared.links.len()
            && self
                .links
                .iter()
                .zip(&declared.links)
                .all(|(actual, expected)| {
                    actual.target == expected.target && relative(&actual.path, &expected.path)
                })
            && relative_path(location).is_ok()
            && location.split('/').all(|part| !matches!(part, "" | "."))
            && logical.starts_with(&declared.sdk_root)
            && logical != Path::new(&declared.sdk_root)
    }

    /// Observe only the named components. Each directory hop must be the selected SDK
    /// root (or its next sibling); each file hop must be the current terminal name.
    pub fn resolve(&self, location: &str) -> Result<PathBuf, String> {
        self.validate(Some(&self.platform))?;
        let mut sdk_root = PathBuf::from(&self.sdk_root);
        let logical = sdk_root.parent().ok_or("invalid SDK root")?.join(location);
        if !logical.to_str().is_some_and(absolute_normal)
            || logical == sdk_root
            || !logical.starts_with(&sdk_root)
        {
            return Err(format!(
                "E_INPUT_PATH: SDK input outside selected SDK: {location}"
            ));
        }
        let mut links = self.links.iter().peekable();
        let mut components = logical.components().peekable();
        let mut path = PathBuf::new();
        while let Some(component) = components.next() {
            path.push(component);
            let terminal = components.peek().is_none();
            loop {
                let fail = |message: &str| format!("E_INPUT_PATH: {}: {message}", path.display());
                let metadata = fs::symlink_metadata(&path).map_err(|e| fail(&e.to_string()))?;
                if !metadata.is_symlink() {
                    if links
                        .peek()
                        .is_some_and(|link| Path::new(&link.path) == path)
                    {
                        return Err(fail("declared SDK alias is no longer a symlink"));
                    }
                    if if terminal {
                        !metadata.is_file()
                    } else {
                        !metadata.is_dir()
                    } {
                        return Err(fail(if terminal {
                            "SDK input is not a regular file"
                        } else {
                            "SDK path component is not a directory"
                        }));
                    }
                    break;
                }
                let link = links
                    .next()
                    .filter(|link| Path::new(&link.path) == path && (terminal || path == sdk_root))
                    .ok_or_else(|| fail("undeclared SDK symlink"))?;
                let target = fs::read_link(&path).map_err(|e| fail(&e.to_string()))?;
                if target.as_os_str() != std::ffi::OsStr::new(&link.target) {
                    return Err(fail(&format!(
                        "SDK alias target differs: expected {}, observed {}",
                        link.target,
                        target.display()
                    )));
                }
                if !terminal && !link.target.ends_with(".sdk") {
                    return Err(fail("SDK directory alias must name a sibling SDK"));
                }
                path.set_file_name(&link.target);
                if !terminal {
                    sdk_root.clone_from(&path);
                }
            }
        }
        if let Some(link) = links.next() {
            return Err(format!("E_INPUT_PATH: unobserved SDK alias: {}", link.path));
        }
        if path != Path::new(&self.resolved) {
            return Err(format!(
                "E_INPUT_PATH: SDK resolved path differs: expected {}, observed {}",
                self.resolved,
                path.display()
            ));
        }
        Ok(path)
    }
}

#[cfg(not(verus_keep_ghost))]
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
