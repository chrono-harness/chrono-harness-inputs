//! Run an installed tool with the host's output and time limits.
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
pub struct CommandSpec {
    pub program: String,
    pub args: Vec<String>,
    pub env: BTreeMap<String, String>,
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Lengths {
    exit_code: i32,
    stdout_length: usize,
    stderr_length: usize,
}

use vstd::prelude::*;

verus! {
pub const LF: u8 = 10;

/// Keep ownership of the pipe on either write failure so it can always be closed.
fn write_request<W, F: Fn(W, &[u8]) -> (W, Result<(), String>)>(
    pipe: W, mut header: Vec<u8>, input: &[u8], write: F,
) -> (out: (W, Result<(), String>))
    requires forall|w: W, buf: &[u8]| write.requires((w, buf)),
    ensures exists|line: &[u8], next: W, sent: Result<(), String>|
        line@ == header@.push(LF) && #[trigger] write.ensures((pipe, line), (next, sent))
        && match sent {
            Err(_) => out == (next, sent),
            Ok(()) => write.ensures((next, input), out),
        },
{
    header.push(LF);
    let (next, sent) = write(pipe, &header);
    match sent {
        Err(_) => (next, sent),
        Ok(()) => write(next, input),
    }
}

pub(crate) fn command_status<F: FnOnce() -> String>(
    success: bool, written: Result<(), String>, failed: F,
) -> (out: Result<(), String>)
    requires !success ==> failed.requires(()),
    ensures if success { out == written } else { out matches Err(e) && failed.ensures((), e) },
{
    if success { written } else { Err(failed()) }
}

pub(crate) fn command_error<F: FnOnce() -> String>(text: Result<(&str, &str), String>, fallback: F)
    -> (error: String)
    requires text matches Ok((s, _)) && s@.len() == 0 ==> fallback.requires(()),
    ensures match text {
        Err(e) => error == e,
        Ok((s, trimmed)) => if s@.len() == 0 { fallback.ensures((), error) }
            else { error@ == trimmed@ },
    },
{
    match text {
        Err(e) => e,
        Ok((s, trimmed)) => if s.is_empty() { fallback() } else { trimmed.to_string() },
    }
}

/// The JSON header ends at the first LF. The binary payload may contain any bytes.
pub fn response_parts(bytes: &[u8]) -> (parts: Option<(&[u8], &[u8])>)
    ensures
        parts.is_none() == (forall|i: int| 0 <= i < bytes.len() ==> #[trigger] bytes@[i] != LF),
        match parts {
            Some((header, payload)) => {
                &&& header.len() < bytes.len()
                &&& bytes@[header.len() as int] == LF
                &&& forall|i: int| 0 <= i < header.len() ==> #[trigger] bytes@[i] != LF
                &&& header@ == bytes@.subrange(0, header.len() as int)
                &&& payload@ == bytes@.subrange(header.len() as int + 1, bytes.len() as int)
            },
            None => true,
        },
{
    let mut i = 0;
    while i < bytes.len()
        invariant
            0 <= i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] bytes@[j] != LF,
        decreases bytes.len() - i,
    {
        if bytes[i] == LF {
            let (header, rest) = bytes.split_at(i);
            let (_, payload) = rest.split_at(1);
            return Some((header, payload));
        }
        i += 1;
    }
    None
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bc568dcd3ef183bb0d8c86e74d5576b7f0d1ca48d34b44bc600ef3419a47d3f6 Launch the OS child and return its input pipe and wait handle to the command protocol.
pub(crate) fn run(
    root: &Path,
    spec: &CommandSpec,
    input: &[u8],
) -> Result<(i32, Vec<u8>, Vec<u8>), String> {
    #[cfg(feature = "test-support")]
    if let Some(reply) = crate::test_support::TOOL_REPLY.get() {
        return reply(root, spec, input);
    }
    run_with(root, spec, input, |mut command| {
        let mut child = command.spawn()?;
        let stdin = child.stdin.take().expect("piped stdin");
        Ok((stdin, move || child.wait_with_output()))
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f9c2c6e6f8dff683105ee0990b061714f11459abcf315fe7d07071730cf9f0ad Bind serde, pipe writes and child output to the verified request, status and frame checks.
pub fn run_with<W: Write, J: FnOnce() -> std::io::Result<std::process::Output>>(
    root: &Path,
    spec: &CommandSpec,
    input: &[u8],
    start: impl FnOnce(Command) -> std::io::Result<(W, J)>,
) -> Result<(i32, Vec<u8>, Vec<u8>), String> {
    let header = serde_json::to_vec(spec).map_err(|error| error.to_string())?;
    let mut command = Command::new("chrono-harness");
    command
        .arg("run-command-v1")
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let (stdin, wait) =
        start(command).map_err(|error| format!("chrono-harness run-command-v1: {error}"))?;
    let (stdin, written) = write_request(stdin, header, input, |mut pipe, bytes| {
        let result = pipe.write_all(bytes).map_err(|e| e.to_string());
        (pipe, result)
    });
    let result =
        crate::artifacts::close_and_wait(stdin, drop, wait).map_err(|error| error.to_string())?;
    command_status(result.status.success(), written, || {
        command_error(
            std::str::from_utf8(&result.stderr)
                .map(|s| (s, s.trim_end_matches('\n')))
                .map_err(|e| e.to_string()),
            || format!("chrono-harness run-command-v1: {}", result.status),
        )
    })?;
    let (header, bytes) = response_parts(&result.stdout).ok_or("invalid command result header")?;
    let lengths: Lengths = serde_json::from_slice(header).map_err(|error| error.to_string())?;
    let (stdout, stderr) = crate::command_frame::split(
        bytes,
        lengths.stdout_length,
        lengths.stderr_length,
        spec.output_limit_bytes,
    )
    .ok_or("invalid command result lengths")?;
    Ok((lengths.exit_code, stdout.into(), stderr.into()))
}
