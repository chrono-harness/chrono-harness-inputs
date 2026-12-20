#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn host_root_argument<T, F: Fn(&T) -> bool>(args: &[T], flag: F) -> (out: Option<&T>)
    requires forall|a: &T| flag.requires((a,)),
    ensures match out {
        Some(value) => exists|i: int| 0 <= i && i + 1 < args.len() &&
            value == &args@[i + 1] && #[trigger] flag.ensures((&args@[i],), true) &&
            forall|j: int| 0 <= j < i ==> #[trigger] flag.ensures((&args@[j],), false),
        None => forall|j: int| 0 <= j && j + 1 < args.len() ==> #[trigger] flag.ensures((&args@[j],), false),
    },
{
    let mut i = 0;
    while args.len() - i > 1
        invariant i <= args.len(), forall|a: &T| flag.requires((a,)),
            forall|j: int| 0 <= j < i ==> #[trigger] flag.ensures((&args@[j],), false),
        decreases args.len() - i,
    {
        if flag(&args[i]) {
            assert(flag.ensures((&args@[i as int],), true));
            return Some(&args[i + 1]);
        }
        i += 1;
    }
    None
}

pub(crate) fn route_cli<D, L>(policy: Result<(), (bool, String)>, direct: D, logged: L)
    -> (out: Result<u8, String>)
    where D: FnOnce() -> u8, L: FnOnce() -> Result<u8, String>
    requires policy.is_ok() ==> logged.requires(()),
        policy matches Err((true, _)) ==> direct.requires(()),
    ensures match policy {
        Ok(()) => logged.ensures((), out),
        Err((true, _)) => out matches Ok(code) && direct.ensures((), code),
        Err((false, e)) => out == Err::<u8, String>(e),
    },
{
    match policy {
        Ok(()) => logged(),
        Err((true, _)) => Ok(direct()),
        Err((false, e)) => Err(e),
    }
}

/// Preserve the process status used by the caller and the diagnostics session.
pub(crate) fn output_code<T>(result: &Result<T, String>) -> (code: u8)
    ensures code == if result.is_ok() { 0u8 } else { 2u8 },
{
    match result { Ok(_) => 0, Err(_) => 2 }
}

pub(crate) enum Completion {
    Confirmed(u8),
    WorkError(String),
    LoggerMismatch(u8),
}

pub(crate) fn finish<F: FnOnce(&String)>(result: Result<u8, String>, report: F) -> (status: u8)
    requires result matches Err(e) ==> report.requires((&e,)),
    ensures match result {
        Ok(code) => status == code,
        Err(error) => status == 2 && report.ensures((&error,), ()),
    },
{
    match result {
        Ok(code) => code,
        Err(error) => { report(&error); 2 }
    }
}

pub(crate) fn logged_work<W: FnOnce() -> Result<(), String>, R: FnOnce(String) -> Result<(), String>>(
    ready: bool, work: W, report: R,
) -> (out: Result<u8, String>)
    requires ready ==> work.requires(()),
        forall|e: String| ready && #[trigger] work.ensures((), Err::<(), String>(e)) ==> report.requires((e,)),
    ensures if !ready { out matches Err(e) && e@ == "chrono-diagnostics did not open the CLI log"@ }
        else { exists|r: Result<(), String>| #[trigger] work.ensures((), r)
            && match r {
                Ok(()) => out == Ok::<u8, String>(0),
                Err(e) => match out {
                    Ok(code) => code == 2 && report.ensures((e,), Ok::<(), String>(())),
                    Err(reason) => report.ensures((e,), Err::<(), String>(reason)),
                },
            }
        },
{
    if !ready { return Err("chrono-diagnostics did not open the CLI log".to_string()); }
    let result = work();
    let code = output_code(&result);
    if let Err(e) = result {
        assert(work.ensures((), Err::<(), String>(e)));
        report(e)?;
        return Ok(code);
    }
    assert(work.ensures((), result));
    Ok(code)
}


/// A failed request keeps its original error. A completed request requires
/// the logger to have exited with that exact code, including after CLI errors.
pub(crate) fn completion(result: Result<u8, String>, observed: Option<i32>) -> (out: Completion)
    ensures match result {
        Err(e) => out == Completion::WorkError(e),
        Ok(wanted) => match observed {
            Some(code) if code as int == wanted as int => out == Completion::Confirmed(wanted),
            _ => out == Completion::LoggerMismatch(wanted),
        },
    },
{
    match result {
        Err(e) => Completion::WorkError(e),
        Ok(wanted) => match observed {
            Some(code) if code == wanted as i32 => Completion::Confirmed(wanted),
            _ => Completion::LoggerMismatch(wanted),
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
use serde_json::json;
#[cfg(not(verus_keep_ghost))]
use std::{
    ffi::OsString,
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Command, ExitCode, Stdio},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary dcd884ae9efbf89ef6963d61b87f44d5d08775ff452f628d92b569a4cd1d03c5 Write and flush the command result through the process stdout lock.
fn work(root: &Path, args: &[OsString]) -> Result<(), String> {
    let text = chrono_inputs::run_os(root, args)?;
    let mut stdout = std::io::stdout().lock();
    stdout
        .write_all(text.as_bytes())
        .and_then(|()| stdout.flush())
        .map_err(|e| format!("E_OUTPUT: stdout: {e}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary cb61ad8f6d4ee9c53f98feccc1f2ad2a878089ab3d2256fbc7eb0c36b18c92ba Write the CLI diagnostic to standard error.
fn report_error(error: &str) {
    let _ = writeln!(std::io::stderr().lock(), "{error}");
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 126b5b7a210af5be80ecf4faf09f1bceb16c2988010517aa1317842d1ee83c67 Supply OS arguments, current directory and policy metadata to the verified logger selection.
fn run() -> Result<u8, String> {
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    let args = std::env::args_os().skip(1).collect::<Vec<_>>();
    let root = host_root_argument(&args, |item| item == "--host-root")
        .map(PathBuf::from)
        .unwrap_or_else(|| cwd.clone());
    let policy = root.join(".chrono-harness/logging.json");
    route_cli(
        policy
            .symlink_metadata()
            .map(|_| ())
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        || finish(work(&cwd, &args).map(|()| 0), |e| report_error(e)),
        || logged_cli(&root, &cwd, &args),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a7498e3e12d98100f3e946161eeec4aa82498a284997bdbbbeb136967a07ac88 Open and reap the diagnostic process and exchange JSON frames for verified readiness and completion decisions.
fn logged_cli(root: &Path, cwd: &Path, args: &[OsString]) -> Result<u8, String> {
    let operation = args.first().and_then(|arg| arg.to_str()).unwrap_or("cli");
    let mut child = Command::new("chrono-diagnostics")
        .arg("cli-events-v1")
        .arg(root)
        .args(["chrono-inputs", operation])
        .arg(std::process::id().to_string())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("chrono-diagnostics cli-events-v1: {e}"))?;
    let mut writer = child.stdin.take().expect("piped stdin");
    let mut reader = BufReader::new(child.stdout.take().expect("piped stdout"));
    let result = (|| -> Result<u8, String> {
        let mut line = String::new();
        reader.read_line(&mut line).map_err(|e| e.to_string())?;
        let ready =
            serde_json::from_str::<serde_json::Value>(&line).ok() == Some(json!({"ready":true}));
        let status = logged_work(
            ready,
            || work(cwd, args),
            |error| {
                report_error(&error);
                serde_json::to_writer(&mut writer, &json!({"diagnostic":error}))
                    .map_err(|e| e.to_string())?;
                writer.write_all(b"\n").map_err(|e| e.to_string())
            },
        )?;
        serde_json::to_writer(&mut writer, &json!({"exit_code":status}))
            .map_err(|e| e.to_string())?;
        writer
            .write_all(b"\n")
            .and_then(|()| writer.flush())
            .map_err(|e| e.to_string())?;
        Ok(status)
    })();
    drop(writer);
    let status = child.wait().map_err(|e| e.to_string())?;
    match completion(result, status.code()) {
        Completion::Confirmed(code) => Ok(code),
        Completion::WorkError(error) => Err(error),
        Completion::LoggerMismatch(wanted) => Err(format!(
            "chrono-diagnostics cli-events-v1 exited {status} after {wanted}"
        )),
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 970fdc1f0e847cd6f05ee47cdd4b11f57d430d09a0247128b24ce350e73903bb Convert the verified terminal status to the operating system exit code.
fn main() -> ExitCode {
    finish(run(), |e| report_error(e)).into()
}
