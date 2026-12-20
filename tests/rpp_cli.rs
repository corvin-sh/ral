use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

fn fixture(script: &str) -> (PathBuf, PathBuf) {
    let stamp = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let directory = std::env::temp_dir().join(format!("ralc-rpp-{}-{stamp}", std::process::id()));
    fs::create_dir(&directory).unwrap();
    let path = directory.join("rpp.py");
    fs::write(&path, script).unwrap();
    (directory, path)
}

#[test]
fn package_cannot_replace_the_binary_output() {
    let output = Command::new(env!("CARGO_BIN_EXE_ralc"))
        .args([
            "build",
            "examples/transfer.ral",
            "-o",
            "same-output",
            "--rpp",
            "./same-output",
        ])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("must differ from the binary output"));
}

#[test]
fn proof_never_resolves_a_relative_script_override() {
    let output = Command::new(env!("CARGO_BIN_EXE_ralc"))
        .env("RAL_RPP", "rpp.py")
        .args(["proof", "verify", "bundle.rpp"])
        .output()
        .unwrap();
    assert!(!output.status.success());
    let result: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(result["status"], "blocked");
    assert!(result["message"].as_str().unwrap().contains("absolute script path"));
}

#[test]
fn proof_refuses_zero_exit_with_blocked_json() {
    let (directory, script) =
        fixture("import json\nprint(json.dumps({'status':'blocked','message':'missing proof'}))\n");
    let output = Command::new(env!("CARGO_BIN_EXE_ralc"))
        .env("RAL_RPP", &script)
        .args(["proof", "verify", "bundle.rpp"])
        .output()
        .unwrap();
    let _ = fs::remove_dir_all(directory);
    assert!(!output.status.success());
    let result: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(result["status"], "blocked");
    assert_eq!(result["message"], "missing proof");
}
