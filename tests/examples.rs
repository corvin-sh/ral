//! Every accepted example must check (exit 0); every rejected example must be refused (exit 1).
//! Accepted examples live in `examples/accepted/` (any depth) or, in the older layout, directly in `examples/`;
//! rejected ones in `examples/rejected/` (any depth).
//! Needs z3 on PATH (and cargo for executable core modules); skipped with a message if z3 is absent.

use std::path::{Path, PathBuf};
use std::process::Command;

/// `.ral` files in `dir`, recursing into subfolders when `recurse` is set; sorted by path.
fn sources(dir: &Path, recurse: bool) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for path in std::fs::read_dir(&dir)
            .into_iter()
            .flatten()
            .flatten()
            .map(|entry| entry.path())
        {
            if path.is_dir() {
                if recurse {
                    pending.push(path);
                }
            } else if path.extension().is_some_and(|ext| ext == "ral") {
                files.push(path);
            }
        }
    }
    files.sort();
    files
}

fn z3_available() -> bool {
    Command::new("z3")
        .arg("-version")
        .output()
        .is_ok_and(|out| out.status.success())
}

fn check_all(files: &[PathBuf], expected: i32) {
    let receipts = std::env::temp_dir().join(format!("ralc-examples-{}", std::process::id()));
    let mut failures = Vec::new();
    for file in files {
        let out = Command::new(env!("CARGO_BIN_EXE_ralc"))
            .args(["check", "--no-receipts"])
            .arg(file)
            .env("RAL_RECEIPTS_DIR", &receipts)
            .output()
            .expect("run ralc");
        if out.status.code() != Some(expected) {
            failures.push(format!(
                "{}: exit {:?}, expected {expected}\n{}",
                file.display(),
                out.status.code(),
                String::from_utf8_lossy(&out.stderr)
            ));
        }
    }
    let _ = std::fs::remove_dir_all(&receipts);
    assert!(
        failures.is_empty(),
        "{} of {} examples failed:\n{}",
        failures.len(),
        files.len(),
        failures.join("\n")
    );
}

fn examples() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("examples")
}

#[test]
fn accepted_examples_check() {
    if !z3_available() {
        eprintln!("skipping: z3 not on PATH");
        return;
    }
    let mut files = sources(&examples().join("accepted"), true);
    files.extend(sources(&examples(), false));
    assert!(!files.is_empty(), "no accepted examples found");
    check_all(&files, 0);
}

#[test]
fn rejected_examples_fail() {
    if !z3_available() {
        eprintln!("skipping: z3 not on PATH");
        return;
    }
    let files = sources(&examples().join("rejected"), true);
    assert!(!files.is_empty(), "no rejected examples found");
    check_all(&files, 1);
}
