//! Release acceptance for chrono-inputs.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn deployed_release_workflow() -> &'static str {
    include_str!("../../../.github/workflows/release.yml")
}

fn rejected(code:i32,diagnostic_bytes:usize)->(ok:bool)
    ensures ok == (code == 2 && diagnostic_bytes > 0),
{ code==2 && diagnostic_bytes>0 }
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use std::{
        env, fs,
        io::Write,
        path::{Path, PathBuf},
        process::Command,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Run<'a> = dyn FnMut(&mut Command) -> Result<(i32, Vec<u8>, Vec<u8>)> + 'a;

    fn exercise(binary: &Path, temp: &Path, run: &mut Run<'_>) -> Result<()> {
        let (code, out, err) = run(Command::new(binary).arg("--help"))?;
        std::io::stderr().write_all(&err)?;
        let mut found = false;
        for line in String::from_utf8_lossy(&out)
            .split('\n')
            .filter(|s| s.contains("chrono-inputs compose"))
        {
            found = true;
            println!("{line}");
        }
        if !found || code != 0 {
            return Err("missing compose help".into());
        }
        let (code, out, err) = run(Command::new(binary).arg("compose"))?;
        std::io::stdout().write_all(&out)?;
        fs::write(temp.join("compose-error"), &err)?;
        if !rejected(code, err.len()) {
            return Err(format!("unexpected compose rejection, exit {code}").into());
        }
        Ok(())
    }

    pub fn build() -> Result<()> {
        if !env::args().skip(1).eq(["--build"]) {
            return Err("expected --build".into());
        }
        let temp = PathBuf::from(env::var("RUNNER_TEMP")?);
        let binary = PathBuf::from(env::var("CARGO_TARGET_DIR")?).join("release/chrono-inputs");
        exercise(&binary, &temp, &mut |cmd| {
            let out = cmd.output()?;
            Ok((
                out.status.code().ok_or("child terminated by signal")?,
                out.stdout,
                out.stderr,
            ))
        })?;
        let dist = temp.join("dist");
        fs::create_dir(&dist)?;
        fs::copy(
            binary,
            dist.join(format!("chrono-inputs-{}", env::var("PLATFORM")?)),
        )?;
        Ok(())
    }

    #[test]
    fn release_uploads_the_exercised_inputs_binary() {
        let workflow: serde_yaml::Value =
            serde_yaml::from_str(deployed_release_workflow()).unwrap();
        let steps = workflow["jobs"]["build"]["steps"].as_sequence().unwrap();
        let build = steps.iter().position(|s| s["run"].is_string()).unwrap();
        let observer = &steps[build];
        assert_eq!(observer["shell"], "bash");
        assert_eq!(observer["env"]["PLATFORM"], "${{ matrix.platform }}");
        assert_eq!(
            observer["env"]["CARGO_TARGET_DIR"],
            "${{ runner.temp }}/target"
        );
        assert_eq!(
            observer["run"]
                .as_str()
                .unwrap()
                .lines()
                .collect::<Vec<_>>(),
            [
                "set -euo pipefail",
                "cargo build --release --locked --manifest-path crates/inputs/Cargo.toml",
                "cargo run --quiet --release --locked --manifest-path crates/inputs-tests/Cargo.toml --example release_observation -- --build",
            ]
        );
        let upload = &steps[build + 1];
        assert!(
            upload["uses"]
                .as_str()
                .unwrap()
                .starts_with("actions/upload-artifact@")
        );
        assert_eq!(upload["with"]["name"], "${{ matrix.platform }}");
        assert_eq!(upload["with"]["path"], "${{ runner.temp }}/dist/");
        assert_eq!(upload["with"]["if-no-files-found"], "error");
    }

    #[test]
    fn keeps_missing_compose_diagnostic() {
        for (help, code, err, ok) in [
            ("usage: chrono-inputs compose", 2, "bad", true),
            ("chrono-inputs", 2, "bad", false),
            ("chrono-inputs compose", 1, "bad", false),
            ("chrono-inputs compose", 2, "", false),
        ] {
            let root = tempfile::tempdir().unwrap();
            let mut calls = 0;
            let result = exercise(Path::new("/program"), root.path(), &mut |cmd| {
                calls += 1;
                assert_eq!(cmd.get_program(), "/program");
                if calls == 1 {
                    assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["--help"]);
                    Ok((0, help.as_bytes().to_vec(), vec![]))
                } else {
                    assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["compose"]);
                    Ok((code, vec![], err.as_bytes().to_vec()))
                }
            });
            assert_eq!(result.is_ok(), ok);
            if calls == 2 {
                assert_eq!(
                    fs::read(root.path().join("compose-error")).unwrap(),
                    err.as_bytes()
                );
            } else {
                assert_eq!(help, "chrono-inputs");
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    native::build()
}
