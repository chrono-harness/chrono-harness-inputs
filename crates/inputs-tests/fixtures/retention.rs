#![allow(unexpected_cfgs)]

#[cfg(not(verus_keep_ghost))]
fn main() {
    use std::{
        fs,
        io::{self, BufRead, Write},
        os::unix::fs::MetadataExt,
    };
    assert_eq!(
        std::env::args().skip(1).collect::<Vec<_>>(),
        ["retained-artifacts-v1"]
    );
    let mode = fs::read_to_string("mode").unwrap();
    fs::File::create_new("started").unwrap();
    if mode == "lease" {
        let fd = std::env::var("LEASE").unwrap().parse::<i32>().unwrap();
        let mut stat = std::mem::MaybeUninit::<libc::stat>::uninit();
        // SAFETY: fstat writes a full stat on success, and returns EBADF for a closed fd.
        assert_eq!(unsafe { libc::fstat(fd, stat.as_mut_ptr()) }, 0);
        // SAFETY: fstat succeeded above.
        let stat = unsafe { stat.assume_init() };
        let stage = fs::read_dir(".chrono-harness/state/inputs/staging")
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .metadata()
            .unwrap();
        assert_eq!(
            (stat.st_dev as u64, stat.st_ino as u64),
            (stage.dev(), stage.ino())
        );
    } else {
        assert!(std::env::var_os("LEASE").is_none());
    }
    let mut requests = io::stdin().lock().lines();
    let mut seen = vec![requests.next().unwrap().unwrap()];
    if mode == "exit" {
        std::process::exit(7);
    }
    let mut out = io::stdout().lock();
    if mode == "reject" {
        writeln!(out, "{{\"Err\":\"denied\"}}").unwrap();
    } else {
        writeln!(out, "{{\"Ok\":true}}").unwrap();
        out.flush().unwrap();
        seen.push(requests.next().unwrap().unwrap());
        writeln!(out, "{{\"Ok\":null}}").unwrap();
    }
    out.flush().unwrap();
    assert!(requests.next().is_none());
    fs::write("closed", seen.join("\n")).unwrap();
}
