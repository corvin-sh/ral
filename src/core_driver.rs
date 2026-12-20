//! Bootstrap-seed integration for the executable core; no compiler delegation.
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use ring::digest::{digest, SHA256};
use serde_json::json;

const MANIFEST: &str = "[package]\nname = \"ral-core-app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n\n[dependencies]\nlibc = \"=0.2.191\"\nring = \"=0.17.14\"\n\n[profile.release]\noverflow-checks = true\n";

pub(crate) fn sha256(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let hash = digest(&SHA256, bytes);
    let mut encoded = String::with_capacity(64);
    for byte in hash.as_ref() {
        encoded.push(HEX[usize::from(byte >> 4)] as char);
        encoded.push(HEX[usize::from(byte & 15)] as char);
    }
    encoded
}

fn write_json(path: &Path, value: &serde_json::Value) -> Result<(), String> {
    let mut encoded = serde_json::to_vec_pretty(value).map_err(|e| e.to_string())?;
    encoded.push(b'\n');
    fs::write(path, encoded).map_err(|e| format!("{}: {e}", path.display()))
}

fn compile_and_build(
    source: &Path,
    text: &str,
    directory: &Path,
    binary: Option<&Path>,
    seq_layout: bool,
    proof_native: bool,
) -> Result<(), String> {
    let mut witnesses = proof_native.then(Vec::new);
    let generated = crate::core::compile(source, directory, seq_layout, witnesses.as_mut())?;
    let canonical_source = source
        .canonicalize()
        .map_err(|e| format!("{}: {e}", source.display()))?;
    let source_name = canonical_source.to_str().ok_or("core source path must be UTF-8")?;
    let closure_path = directory.join("core-source-closure.json");
    let sources: BTreeMap<String, String> =
        serde_json::from_slice(&fs::read(&closure_path).map_err(|e| format!("{}: {e}", closure_path.display()))?)
            .map_err(|e| format!("invalid core source closure receipt: {e}"))?;
    let source_hash = sha256(text.as_bytes());
    if sources.get(source_name) != Some(&source_hash) {
        return Err("core root source changed during compilation or is absent from the captured closure".into());
    }
    if sources
        .values()
        .any(|hash| hash.len() != 64 || !hash.bytes().all(|b| b.is_ascii_hexdigit()))
    {
        return Err("core source closure contains an invalid SHA256".into());
    }
    let host = crate::core::host_source();
    let host_hash = sha256(host.as_bytes());
    let generated_hash = sha256(generated.as_bytes());
    fs::create_dir(directory.join("src")).map_err(|e| e.to_string())?;
    super::write(&directory.join("src/main.rs"), &generated)?;
    super::write(&directory.join("src/host.rs"), host)?;
    super::write(&directory.join("Cargo.toml"), MANIFEST)?;
    let producer = std::env::current_exe().map_err(|e| e.to_string())?;
    let producer_hash = sha256(&fs::read(&producer).map_err(|e| e.to_string())?);
    write_json(
        &directory.join("compiler-closure.json"),
        &json!({
            "compiler_stage": "ral",
            "producer_kind": "rust-bootstrap-seed",
            "producer_executable": producer,
            "producer_sha256": producer_hash,
            "source_sha256": source_hash,
            "sources": sources,
            "generated": {
                "src/main.rs": generated_hash,
                "src/host.rs": host_hash,
            },
            "host_source_sha256": host_hash,
            "native_dependencies": {"libc": "0.2.191", "ring": "0.17.14"},
            "scope": "Captured RAL module closure and generated Rust/host bytes; not a compiler soundness or native refinement proof"
        }),
    )?;
    let manifest = directory.join("Cargo.toml");
    let target = directory.join("target");
    let operation = if binary.is_some() { "build" } else { "check" };
    let mut command = Command::new("cargo");
    command.arg(operation);
    if binary.is_some() {
        command.arg("--release");
    }
    command
        .arg("--manifest-path")
        .arg(&manifest)
        .arg("--target-dir")
        .arg(&target);
    // An ABI observation must refer to the runnable target, not a Cargo default
    // from a different workspace or a probe compiled with a second rustc.
    let mut native = None;
    if seq_layout {
        let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        let info = Command::new(&rustc)
            .arg("-vV")
            .output()
            .map_err(|e| format!("cannot identify rustc: {e}"))?;
        let version = String::from_utf8(info.stdout).map_err(|e| e.to_string())?;
        let triple = version
            .lines()
            .find_map(|s| s.strip_prefix("host: "))
            .filter(|s| info.status.success() && !s.is_empty())
            .ok_or("cannot identify rustc host")?;
        command.env("RUSTC", rustc).arg("--target").arg(triple);
        native = Some(target.join(triple));
        write_json(
            &directory.join("seq-toolchain.json"),
            &json!({"target": triple, "rustc": version}),
        )?;
    }
    write_json(
        &directory.join("backend-invocation.json"),
        &json!({
            "program": "cargo", "operation": operation, "release": binary.is_some(),
            "manifest": manifest, "target_dir": target, "completed": false,
            "scope": "Rust backend performs a secondary native type/ownership check after the RAL core frontend"
        }),
    )?;
    let result = command
        .output()
        .map_err(|e| format!("cannot launch Rust backend: {e}"))?;
    super::write(&directory.join("cargo.stdout"), &result.stdout)?;
    super::write(&directory.join("cargo.stderr"), &result.stderr)?;
    write_json(
        &directory.join("backend-result.json"),
        &json!({
            "completed": true, "passed": result.status.success(), "exit": result.status.code(),
            "stdout": "cargo.stdout", "stderr": "cargo.stderr"
        }),
    )?;
    if !result.status.success() {
        return Err(format!(
            "core Rust backend failed ({}):\n{}",
            result.status,
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    let built = native.as_ref().unwrap_or(&target).join("release/ral-core-app");
    if let Some(functions) = witnesses {
        let proofs = directory.join("proofs");
        fs::create_dir(&proofs).map_err(|e| format!("core proofs directory: {e}"))?;
        let artifact = binary
            .map(|_| fs::read(&built).map(|data| sha256(&data)))
            .transpose()
            .map_err(|e| format!("read built Core artifact: {e}"))?;
        let mut packet = json!({
            "schema": "ral.proof-native.v2",
            "source_sha256": source_hash,
            "sources": sources,
            "compiler_sha256": producer_hash,
            "host_sha256": host_hash,
            "generated_sha256": generated_hash,
            "artifact_sha256": artifact,
        });
        packet["functions"] = serde_json::Value::Array(functions);
        write_json(&proofs.join("proof-native.json"), &packet)?;
    }
    if let Some(binary) = binary {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_nanos();
        let temporary = super::suffix(binary, &format!(".install-{}-{stamp}", std::process::id()));
        fs::copy(&built, &temporary).map_err(|e| format!("install {}: {e}", binary.display()))?;
        fs::rename(&temporary, binary).map_err(|e| format!("install {}: {e}", binary.display()))?;
    }
    Ok(())
}

pub(crate) fn execute(
    source: &Path,
    text: &str,
    binary: Option<PathBuf>,
    directory: &Path,
    seq_layout: bool,
    proof_native: bool,
) -> Result<(), String> {
    let directory = directory.to_path_buf();
    super::fresh_directory(&directory)?;
    super::write(&directory.join("source.ral"), text)?;
    let result = compile_and_build(source, text, &directory, binary.as_deref(), seq_layout, proof_native);
    write_json(
        &directory.join("core-result.json"),
        &json!({
            "passed": result.is_ok(), "error": result.as_ref().err(),
            "compiler_stage": "ral", "producer_kind": "rust-bootstrap-seed",
            "scope": "Executable core frontend plus Rust backend verification, not --certify-scalar or full native refinement"
        }),
    )?;
    result
}
