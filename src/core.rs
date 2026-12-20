//! Executable RAL core profile. The old API/proof profile is dispatched by the caller, unchanged.
//! Core functions are fallible `Result<T, String>` internally; errors terminate the executable
//! with a nonzero status. This is an operational contract, not a verified source refinement.
mod backend;
mod parser;
#[cfg(test)]
mod tests;

use std::collections::HashSet;
use std::path::{Component, Path, PathBuf};

pub fn is_source(source: &str) -> bool {
    parser::is_source(source)
}

/// The complete, separately auditable trusted host ABI copied verbatim into generated src/host.rs.
pub fn host_source() -> &'static str {
    include_str!("core/host.rs")
}

fn read_module(
    path: &Path,
    workspace: &Path,
    seen: &mut HashSet<PathBuf>,
    modules: &mut Vec<parser::Module>,
    receipt: &mut Vec<(String, String)>,
    total: &mut usize,
) -> Result<(), String> {
    let full = path
        .canonicalize()
        .map_err(|e| format!("core source {}: {e}", path.display()))?;
    if !full.starts_with(workspace) {
        return Err(format!("core source escapes workspace: {}", path.display()));
    }
    if seen.contains(&full) {
        return Ok(());
    }
    if seen.len() >= 128 {
        return Err("resource: module closure exceeds 128 files".into());
    }
    seen.insert(full.clone());
    let bytes = std::fs::read(&full).map_err(|e| format!("core source {}: {e}", full.display()))?;
    if bytes.len() > 8 * 1024 * 1024 {
        return Err(format!("resource: core source {} exceeds 8 MiB", full.display()));
    }
    *total = total
        .checked_add(bytes.len())
        .ok_or("resource: source closure size overflow")?;
    if *total > 64 * 1024 * 1024 {
        return Err("resource: source closure exceeds 64 MiB".into());
    }
    let source = std::str::from_utf8(&bytes).map_err(|_| format!("core source {} is not UTF-8", full.display()))?;
    let m = parser::parse(source).map_err(|e| format!("{}: {e}", full.display()))?;
    let file = full
        .file_name()
        .and_then(|x| x.to_str())
        .ok_or("non-UTF8 module filename")?;
    if !file.eq_ignore_ascii_case(&format!("{}.ral", m.name)) {
        return Err(format!("module {} must be in filename {}.ral", m.name, m.name));
    }
    let digest = ring::digest::digest(&ring::digest::SHA256, &bytes);
    let hex = digest.as_ref().iter().map(|b| format!("{b:02x}")).collect::<String>();
    receipt.push((full.to_str().ok_or("non-UTF8 canonical source path")?.to_owned(), hex));
    for import in &m.imports {
        let rel = Path::new(import);
        if rel.as_os_str().is_empty()
            || rel.is_absolute()
            || rel.extension().is_none_or(|s| s != "ral")
            || rel.components().any(|c| !matches!(c, Component::Normal(_)))
            || !import
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'/' | b'_' | b'.' | b'-'))
        {
            return Err(format!("unsafe module import {import:?}"));
        }
        let imported = workspace.join(rel);
        let mut dir = workspace.to_owned();
        for component in rel.components() {
            dir.push(component.as_os_str());
            let metadata = std::fs::symlink_metadata(&dir).map_err(|e| format!("import {import}: {e}"))?;
            if metadata.file_type().is_symlink() {
                return Err(format!("symlink import rejected: {import}"));
            }
        }
        read_module(&imported, workspace, seen, modules, receipt, total)?;
    }
    modules.push(m);
    Ok(())
}
fn json_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if c <= '\u{1f}' => out.push_str(&format!("\\u{:04x}", c as u32)),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Emits generated `src/main.rs`; caller writes `host_source()` as `src/host.rs`.
/// The closure receipt is created once without overwriting existing evidence.
pub fn compile(
    source_path: &Path,
    evidence_dir: &Path,
    seq_layout: bool,
    witnesses: Option<&mut Vec<serde_json::Value>>,
) -> Result<String, String> {
    let full = source_path
        .canonicalize()
        .map_err(|e| format!("core input {}: {e}", source_path.display()))?;
    let workspace = full
        .ancestors()
        .find(|dir| dir.join("Cargo.toml").is_file())
        .ok_or("core source is outside a Cargo workspace")?
        .to_path_buf();
    let mut modules = Vec::new();
    let mut receipt = Vec::new();
    let mut seen = HashSet::new();
    let mut total = 0;
    read_module(&full, &workspace, &mut seen, &mut modules, &mut receipt, &mut total)?;
    let root = modules.last().ok_or("empty module closure")?.name.clone();
    let body = backend::generate(&modules, &root, seq_layout, witnesses)?;
    receipt.sort();
    std::fs::create_dir_all(evidence_dir).map_err(|e| format!("core evidence directory: {e}"))?;
    let closure = format!(
        "{{{}}}\n",
        receipt
            .iter()
            .map(|(path, sha)| format!("{}:{}", json_string(path), json_string(sha)))
            .collect::<Vec<_>>()
            .join(",")
    );
    use std::io::Write;
    let receipt_path = evidence_dir.join("core-source-closure.json");
    let mut file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&receipt_path)
        .map_err(|e| format!("core closure evidence {}: {e}", receipt_path.display()))?;
    file.write_all(closure.as_bytes())
        .and_then(|()| file.sync_all())
        .map_err(|e| format!("core closure evidence write: {e}"))?;
    let mut out = if seq_layout {
        String::from(
            "mod host {\n    include!(\"host.rs\");\n    pub(super) const SEQ_BUDGET: usize = MAX_BUFFER;\n}\n",
        )
    } else {
        String::from("mod host;\n")
    };
    for (path, sha) in &receipt {
        out.push_str(&format!("// source {:?} sha256={}\n", path, sha));
    }
    out.push_str(&body);
    Ok(out)
}
