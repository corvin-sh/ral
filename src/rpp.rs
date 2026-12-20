//! Opt-in bridge to the RPP driver. Python output is always kept as a JSON value.
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::{env, fs};

use serde_json::{json, Value};

pub(crate) fn script() -> Result<PathBuf, String> {
    let path = env::var_os("RAL_RPP").map(PathBuf::from).ok_or_else(|| {
        "set RAL_RPP to the absolute path of the RPP driver; it is not part of this repository".to_string()
    })?;
    if !path.is_absolute() {
        return Err("RAL_RPP must be an absolute script path".into());
    }
    if !fs::metadata(&path).is_ok_and(|metadata| metadata.is_file()) {
        return Err(format!("RPP script is not a file: {}", path.display()));
    }
    Ok(path)
}

fn driver(args: &[OsString]) -> Result<Command, String> {
    let path = script()?;
    let exe = env::current_exe().map_err(|e| format!("cannot identify current ralc executable: {e}"))?;
    let mut command = Command::new(super::cli::PYTHON);
    command.args(["-I", "-B"]).arg(path).args(args).env("RPP_RALC", exe);
    Ok(command)
}

fn invoke(args: &[OsString]) -> Result<(Output, Value), (Value, String)> {
    let output = driver(args)
        .map_err(failure)?
        .output()
        .map_err(|e| failure(format!("cannot launch RPP driver: {e}")))?;
    // One JSON result line is the driver's entire stdout contract. Do not treat
    // a Python traceback, warning, or empty output as a successful package.
    let value: Value = serde_json::from_slice(&output.stdout)
        .map_err(|e| failure(format!("RPP driver did not return one JSON result: {e}")))?;
    if !matches!(
        value.get("status").and_then(Value::as_str),
        Some("verified" | "packaged" | "blocked" | "stale" | "unsupported" | "refuted" | "unknown")
    ) {
        return Err(failure("RPP driver returned a result without a valid status".into()));
    }
    Ok((output, value))
}

fn failure(message: String) -> (Value, String) {
    (json!({"status": "blocked", "message": message}), message)
}

fn message(value: &Value) -> String {
    value
        .get("message")
        .and_then(Value::as_str)
        .map(str::to_owned)
        .unwrap_or_else(|| {
            format!(
                "RPP driver returned status {}",
                value["status"].as_str().unwrap_or("unknown")
            )
        })
}

pub(crate) fn forward(args: &[OsString]) -> i32 {
    // JSON-RPC is duplex. Buffering LSP stdout until exit deadlocks initialization.
    if args.first().is_some_and(|x| x == "lsp") || args.iter().any(|x| x == "--help" || x == "-h") {
        return match driver(args).and_then(|mut cmd| cmd.status().map_err(|e| e.to_string())) {
            Ok(status) => status.code().unwrap_or(1),
            Err(message) => {
                eprintln!("{message}");
                3
            }
        };
    }
    match invoke(args) {
        Ok((output, value)) => {
            let accepted = matches!(value["status"].as_str(), Some("verified" | "packaged"));
            if output.status.success() && accepted {
                println!("{value}");
                return 0;
            }
            if accepted {
                println!(
                    "{}",
                    json!({
                        "status": "blocked",
                        "message": format!("RPP driver returned {} but exited {}", value["status"], output.status),
                        "driver": value
                    })
                );
            } else if value.get("message").and_then(Value::as_str).is_some() {
                println!("{value}");
            } else {
                println!(
                    "{}",
                    json!({
                        "status": value["status"],
                        "message": message(&value),
                        "driver": value
                    })
                );
            }
            output.status.code().filter(|code| *code != 0).unwrap_or(1)
        }
        Err((value, _)) => {
            println!("{value}");
            3
        }
    }
}

pub(crate) fn pack(
    source: &Path,
    evidence: &Path,
    package: &Path,
    artifact: Option<&Path>,
) -> Result<Value, (Value, String)> {
    let mut args: Vec<OsString> = vec![
        "pack".into(),
        source.as_os_str().to_owned(),
        "--evidence".into(),
        evidence.as_os_str().to_owned(),
        "-o".into(),
        package.as_os_str().to_owned(),
    ];
    if let Some(artifact) = artifact {
        args.push("--artifact".into());
        args.push(artifact.as_os_str().to_owned());
    }
    let (output, value) = invoke(&args)?;
    if output.status.success() && value["status"].as_str() == Some("packaged") {
        Ok(value)
    } else {
        let reason = message(&value);
        let value = if value["status"].as_str() == Some("packaged") {
            json!({"status": "blocked", "message": format!("RPP driver exited {}", output.status), "driver": value})
        } else {
            value
        };
        Err((
            value,
            format!("RPP package failed: {reason} (driver exit {})", output.status),
        ))
    }
}
