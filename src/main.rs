mod ast;
mod codegen;
mod core;
mod core_driver;
mod crypto;
mod lowering_validation;
mod parser;
mod scalar_certificate;
mod semantics;
mod verify;

mod cli;
mod rpp;

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};
use std::{fs, process::Command};

fn suffix(path: &Path, extension: &str) -> PathBuf {
    let mut name: OsString = path.as_os_str().to_owned();
    name.push(extension);
    PathBuf::from(name)
}

fn fresh_directory(path: &Path) -> Result<(), String> {
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    fs::create_dir(path).map_err(|e| format!("{}: {e}; refusing to reuse a build/proof directory", path.display()))
}

fn write(path: &Path, content: impl AsRef<[u8]>) -> Result<(), String> {
    fs::write(path, content).map_err(|e| format!("{}: {e}", path.display()))
}

fn check_certificate(directory: &Path) -> Result<(), String> {
    let status = Command::new(cli::PYTHON)
        .arg(directory.join("certify.py"))
        .arg("--build-dir")
        .arg(directory)
        .status()
        .map_err(|e| format!("cannot launch pinned scalar certificate checker: {e}"))?;
    if !status.success() {
        return Err(format!(
            "program-specific scalar certificate failed ({status}); see {}/scalar-certificate-proof/manifest.json",
            directory.display()
        ));
    }
    Ok(())
}

/// Run the verification/build pipeline for an API program (non-core source).
/// `directory` is the fresh receipt (check) or build (`BINARY.build`) directory.
#[allow(clippy::too_many_arguments)]
pub(crate) fn pipeline(
    text: &str,
    program: &ast::Program,
    directory: &Path,
    binary: Option<PathBuf>,
    validate_lowering: bool,
    certify_scalar: bool,
    typed_evidence: bool,
    publish_binary: bool,
) -> Result<(), String> {
    let build = binary.is_some();
    let directory = directory.to_path_buf();
    fresh_directory(&directory)?;
    write(&directory.join("source.ral"), text)?;
    let proofs = directory.join("proofs");
    fs::create_dir(&proofs).map_err(|e| e.to_string())?;
    verify::check(program, &proofs, typed_evidence.then_some(text))?;
    let generated = if build || validate_lowering {
        let generated = codegen::generate(program)?;
        if validate_lowering {
            lowering_validation::validate(program, &generated)?;
        }
        let admitted = if certify_scalar {
            scalar_certificate::attach_source(&generated, text)
        } else {
            generated
        };
        if validate_lowering {
            write(&directory.join("validated-main.rs"), &admitted)?;
            if certify_scalar {
                let proof = scalar_certificate::reify(program, text, &admitted)?;
                write(&directory.join("scalar-certificate.lean"), proof)?;
                write(
                    &directory.join("ScalarLowering.lean"),
                    include_str!("../proofs/ScalarLowering.lean"),
                )?;
                write(
                    &directory.join("lean-toolchain"),
                    include_str!("../proofs/lean-toolchain"),
                )?;
                write(&directory.join("certify.py"), include_str!("../proofs/certify.py"))?;
            } else {
                write(&directory.join("lowering-validation.txt"),
                    "Exact generated Rust compilation unit matches the independent restricted scalar template. This is structural translation validation; canonical template, Rust syntax/semantics, rustc, runtime, SQLite, VC generator and Z3 remain trusted. No native refinement is claimed.\n")?;
            }
        }
        Some(admitted)
    } else {
        None
    };
    if certify_scalar && !build {
        check_certificate(&directory)?;
    }
    let Some(binary) = binary else {
        return Ok(());
    };
    let generated = generated.ok_or("missing generated source for build")?;
    fs::create_dir(directory.join("src")).map_err(|e| e.to_string())?;
    fs::create_dir_all(directory.join("runtime/src")).map_err(|e| e.to_string())?;
    fs::create_dir_all(directory.join("runtime/src/outbound")).map_err(|e| e.to_string())?;
    fs::create_dir_all(directory.join("runtime/src/relational")).map_err(|e| e.to_string())?;
    fs::create_dir_all(directory.join("runtime/src/protocol")).map_err(|e| e.to_string())?;
    write(&directory.join("src/main.rs"), generated)?;
    if certify_scalar {
        check_certificate(&directory)?;
    }
    for (name, source) in [
        ("lib.rs", include_str!("../runtime/src/lib.rs")),
        ("auth.rs", include_str!("../runtime/src/auth.rs")),
        ("coordination.rs", include_str!("../runtime/src/coordination.rs")),
        ("collection.rs", include_str!("../runtime/src/collection.rs")),
        ("stream.rs", include_str!("../runtime/src/stream.rs")),
        ("crypto.rs", include_str!("../runtime/src/crypto.rs")),
        ("relational.rs", include_str!("../runtime/src/relational.rs")),
        (
            "relational/tests.rs",
            include_str!("../runtime/src/relational/tests.rs"),
        ),
        ("multi.rs", include_str!("../runtime/src/multi.rs")),
        ("security.rs", include_str!("../runtime/src/security.rs")),
        ("secrets.rs", include_str!("../runtime/src/secrets.rs")),
        ("work.rs", include_str!("../runtime/src/work.rs")),
        ("scope.rs", include_str!("../runtime/src/scope.rs")),
        ("outbound.rs", include_str!("../runtime/src/outbound.rs")),
        ("outbound/tests.rs", include_str!("../runtime/src/outbound/tests.rs")),
        ("client_route.rs", include_str!("../runtime/src/client_route.rs")),
        ("http_server.rs", include_str!("../runtime/src/http_server.rs")),
        ("response_stream.rs", include_str!("../runtime/src/response_stream.rs")),
        ("storage.rs", include_str!("../runtime/src/storage.rs")),
        ("evolution.rs", include_str!("../runtime/src/evolution.rs")),
        ("restore.rs", include_str!("../runtime/src/restore.rs")),
        ("observability.rs", include_str!("../runtime/src/observability.rs")),
        ("protocol.rs", include_str!("../runtime/src/protocol.rs")),
        ("typed_value.rs", include_str!("../runtime/src/typed_value.rs")),
        ("protocol/typed.rs", include_str!("../runtime/src/protocol/typed.rs")),
        (
            "runtime_application.rs",
            include_str!("../runtime/src/runtime_application.rs"),
        ),
        ("bigint.rs", include_str!("../runtime/src/bigint.rs")),
        ("tests.rs", include_str!("../runtime/src/tests.rs")),
    ] {
        write(&directory.join("runtime/src").join(name), source)?;
    }
    write(
        &directory.join("runtime/Cargo.toml"),
        include_str!("../runtime/Cargo.toml"),
    )?;
    write(&directory.join("Cargo.toml"), "[package]\nname = \"ral-app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\nmembers = [\"runtime\"]\nresolver = \"2\"\n\n[dependencies]\nral-runtime = { path = \"runtime\" }\n\n[profile.release]\noverflow-checks = true\n")?;
    let result = Command::new("cargo")
        .arg("build")
        .arg("--release")
        .arg("--manifest-path")
        .arg(directory.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(directory.join("target"))
        .output()
        .map_err(|e| format!("cannot launch cargo: {e}"))?;
    write(&directory.join("cargo.stdout"), &result.stdout)?;
    write(&directory.join("cargo.stderr"), &result.stderr)?;
    if !result.status.success() {
        return Err(format!(
            "native build failed ({}):\n{}",
            result.status,
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    if publish_binary {
        install_binary(&directory, &binary)?;
    }
    Ok(())
}

pub(crate) fn install_binary(directory: &Path, binary: &Path) -> Result<(), String> {
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_nanos();
    let temporary = suffix(binary, &format!(".install-{}-{stamp}", std::process::id()));
    fs::copy(directory.join("target/release/ral-app"), &temporary)
        .map_err(|e| format!("install {}: {e}", binary.display()))?;
    if let Err(e) = fs::rename(&temporary, binary) {
        let _ = fs::remove_file(&temporary);
        return Err(format!("install {}: {e}", binary.display()));
    }
    Ok(())
}

fn main() {
    std::process::exit(cli::run());
}
