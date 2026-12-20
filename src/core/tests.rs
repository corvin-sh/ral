use super::*;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
static NEXT: AtomicU64 = AtomicU64::new(0);
struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        let root = std::env::temp_dir();
        loop {
            let n = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = root.join(format!("ral-core-{}-{n}", std::process::id()));
            if std::fs::create_dir(&path).is_ok() {
                std::fs::write(path.join("Cargo.toml"), "[workspace]\n").unwrap();
                return Self(path);
            }
        }
    }
    fn file(&self, name: &str, src: &str) -> PathBuf {
        let path = self.0.join(name);
        std::fs::write(&path, src).unwrap();
        path
    }
    fn compile(&self, path: &Path) -> Result<String, String> {
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        compile(path, &self.0.join(format!("evidence-{n}")), false, None)
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn module_tokens_arena_and_native_output() {
    let scratch = Scratch::new();
    scratch.file(
        "Tokens.ral",
        r#"module Tokens;
pub record Token { kind: Int; start: Int; }
pub variant Node { Token(Int), End }
pub fn add(byte: Int, start: Int, tokens: &mut Seq[Token], nodes: &mut Seq[Node]) -> Int {
    append_to[Token](&mut tokens, Token { kind: byte, start: start });
    append_to[Node](&mut nodes, Node.Token(start));
    return length(nodes);
}
pub fn forward(byte: Int, start: Int, tokens: &mut Seq[Token], nodes: &mut Seq[Node]) -> Int {
    return add(byte, start, tokens, nodes);
}
"#,
    );
    let root=scratch.file("Main.ral",r#"module Main;
import "Tokens.ral";
fn check_len(v: &Option[Int], expected: Int) -> Result[Int, Bytes] {
    match v {
        Option.Some(n) => { if n == expected { return ok[Int,Bytes](n); } else { return err[Int,Bytes]("bad length"); } },
        Option.None => { return err[Int,Bytes]("missing length"); }
    }
}
fn byte_count(input: &Bytes) -> Int { return length(input); }
fn return_path(value: Bytes, early: Bool) -> Bytes {
    if early { return value; }
    return value;
}
record Position { position: Int; truth: Bool; }
record Cursor { inner: Position; }
fn advance(record: &mut Cursor) -> Int {
    record.inner.position = record.inner.position + 2;
    record.inner.truth = !record.inner.truth;
    return record.inner.position;
}
fn record(record: Int) -> Int { return record + 1; }
pub fn main() -> Int {
    let cursor: Cursor = Cursor { inner: Position { position: 3, truth: false } };
    if advance(&mut cursor) != 5 || !cursor.inner.truth || record(4) != 5 { return 11; }
    cursor.inner.position = cursor.inner.position + 1;
    if cursor.inner.position != 6 { return 12; }
    if byte_count("") != 0 || byte_count("abc") != 3 || length("") != 0 { return 7; }
    if byte_count("-") != 1 || byte_count("&") != 1 || byte_count("(") != 1 || byte_count("!") != 1 || byte_count("return") != 6 { return 9; }
    let early: Bytes = return_path("early", true);
    let later: Bytes = return_path("later", false);
    if !equal(&early, "early") || !equal(&later, "later") { return 10; }
    let total: Int = 0;
    for i in 0..4 { if i < 2 { continue; } else if i == 2 { total = total + 3; } else { total = total + 4; } }
    if total != 7 { return 8; }
    let input: Bytes = read(64);
    let tokens: Seq[Tokens.Token] = seq[Tokens.Token](64);
    let nodes: Seq[Tokens.Node] = seq[Tokens.Node](64);
    let output: Bytes = bytes(64);
    for i in 0..length(input) { Tokens.forward(get(input, i), i, &mut tokens, &mut nodes); }
    let optional: Option[Int] = some[Int](length(tokens));
    let decision: Result[Int,Bytes] = check_len(&optional, length(input));
    match decision {
        Result.Ok(count) => { if count != length(input) { return fail[Int]("bad count"); } else { } },
        Result.Err(message) => { return fail[Int](message); }
    }
    for i in 0..length(nodes) {
        match at(nodes, i) {
            Tokens.Node.Token(index) => { push_to(&mut output, at(tokens, index).kind); },
            Tokens.Node.End => { }
        }
    }
    write(output);
    return 0;
}
"#);
    let generated = scratch.compile(&root).expect("core compile");
    let crate_dir = scratch.0.join("generated");
    std::fs::create_dir(&crate_dir).unwrap();
    std::fs::create_dir(crate_dir.join("src")).unwrap();
    std::fs::write(crate_dir.join("Cargo.toml"),"[package]\nname=\"core_regression\"\nversion=\"0.1.0\"\nedition=\"2021\"\n[workspace]\n[dependencies]\nring=\"=0.17.14\"\nlibc=\"=0.2.191\"\n").unwrap();
    std::fs::write(crate_dir.join("src/main.rs"), generated).unwrap();
    std::fs::write(crate_dir.join("src/host.rs"), host_source()).unwrap();
    let mut child = std::process::Command::new("cargo")
        .args(["run", "--quiet", "--offline", "--manifest-path"])
        .arg(crate_dir.join("Cargo.toml"))
        .env_remove("CARGO_TARGET_DIR")
        .env("RAL_CORE_SOURCE_ROOT", &scratch.0)
        .env("RAL_CORE_OUTPUT_ROOT", &crate_dir)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    use std::io::Write;
    child.stdin.take().unwrap().write_all(b"abc123").unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert_eq!(result.stdout, b"abc123");
    let evidence = std::fs::read_dir(&scratch.0)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .find(|path| path.file_name().unwrap().to_string_lossy().starts_with("evidence-"))
        .unwrap();
    let receipt: std::collections::BTreeMap<String, String> =
        serde_json::from_slice(&std::fs::read(evidence.join("core-source-closure.json")).unwrap()).unwrap();
    let expected = std::fs::read(&root).unwrap();
    let hash = ring::digest::digest(&ring::digest::SHA256, &expected)
        .as_ref()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    assert_eq!(receipt.get(root.canonicalize().unwrap().to_str().unwrap()), Some(&hash));
    assert_eq!(receipt.len(), 2);
}

#[test]
fn owned_parameters_mutate_without_unlocking_shared_borrows() {
    let s = Scratch::new();
    let root = s.file(
        "Main.ral",
        r#"module Main;
record Cell { n: Int; }
fn adjust(cell: Cell, data: Bytes, value: Int) -> Bytes {
    cell.n = cell.n + 1;
    value = value + 1;
    data = bytes(1);
    push_to(&mut data, cell.n + value);
    return data;
}
pub fn main() -> Int {
    let output: Bytes = adjust(Cell { n: 7 }, "discarded", 56);
    write(output);
    return 0;
}
"#,
    );
    let generated = s.compile(&root).expect("owned parameter compile");
    let crate_dir = s.0.join("owned-parameters");
    std::fs::create_dir_all(crate_dir.join("src")).unwrap();
    std::fs::write(crate_dir.join("Cargo.toml"), "[package]\nname=\"owned_parameters\"\nversion=\"0.1.0\"\nedition=\"2021\"\n[workspace]\n[dependencies]\nring=\"=0.17.14\"\nlibc=\"=0.2.191\"\n").unwrap();
    std::fs::write(crate_dir.join("src/main.rs"), generated).unwrap();
    std::fs::write(crate_dir.join("src/host.rs"), host_source()).unwrap();
    let result = std::process::Command::new("cargo")
        .args(["run", "--quiet", "--offline", "--manifest-path"])
        .arg(crate_dir.join("Cargo.toml"))
        .env_remove("CARGO_TARGET_DIR")
        .output()
        .unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert_eq!(result.stdout, b"A");

    let rejected = s.file(
        "Rejected.ral",
        r#"module Rejected;
record Cell { n: Int; }
fn change(cell: &Cell) -> Int { cell.n = 2; return cell.n; }
pub fn main() -> Int { let cell: Cell = Cell { n: 1 }; return change(&cell); }
"#,
    );
    let error = s
        .compile(&rejected)
        .expect_err("shared parameter field assignment must remain rejected");
    assert!(error.contains("cannot assign through shared borrow"), "{error}");
}

#[test]
fn unsafe_constructs_and_private_boundaries_rejected() {
    let s = Scratch::new();
    s.file(
        "Hidden.ral",
        "module Hidden; record Secret { data: Int; } fn private(x: Int) -> Int { return x; }",
    );
    let cases=[
        ("unknown native escape", "module Main; pub fn main()->Int { rust(\"std::process::Command\"); return 0; }"),
        ("moved bytes", "module Main; pub fn main()->Int { let a:Bytes=bytes(2); let b:Bytes=a; write(a); return 0; }"),
        ("recursive call", "module Main; fn spin(x:Int)->Int { return spin(x); } pub fn main()->Int { return spin(2); }"),
        ("private call", "module Main; import \"Hidden.ral\"; pub fn main()->Int { return Hidden.private(4); }"),
        ("private record", "module Main; import \"Hidden.ral\"; pub fn main()->Int { let x:Hidden.Secret=Hidden.Secret {data:3}; return x.data; }"),
        ("continue outside loop", "module Main; pub fn main()->Int { continue; }"),
        ("exclusive parameter aliases itself", "module Main; fn both(a:&mut Bytes,b:&Bytes)->Int { return length(b); } fn outer(a:&mut Bytes)->Int { return both(a,a); } pub fn main()->Int { let a:Bytes=bytes(1); return outer(&mut a); }"),
        ("immutable parameter cannot forward as mutable", "module Main; fn change(a:&mut Bytes)->Int { return push_to(&mut a,1); } fn outer(a:&Bytes)->Int { return change(a); } pub fn main()->Int { let a:Bytes=bytes(1); return outer(&a); }"),
        ("loop break does not revive moved value", "module Main; pub fn main()->Int { let a:Bytes=bytes(1); for i in 0..1 { let b:Bytes=a; break; } write(a); return 0; }"),
        ("fallthrough move remains unavailable", "module Main; fn choose(a:Bytes,c:Bool)->Bytes { if c { let b:Bytes=a; } return a; } pub fn main()->Int { let a:Bytes=choose(\"x\",true); return length(a); }"),
        ("moved record root field mutation", "module Main; record Cell { n:Int; } pub fn main()->Int { let cell:Cell=Cell {n:1}; let gone:Cell=cell; cell.n=2; return gone.n; }"),
        ("moved nested record field mutation", "module Main; record Cell { n:Int; } record Boxed { inner:Cell; } pub fn main()->Int { let box:Boxed=Boxed {inner:Cell {n:1}}; let gone:Cell=box.inner; box.inner.n=2; return gone.n; }"),
        ("shared borrowed record mutation", "module Main; record Cell { n:Int; } fn change(cell:&Cell)->Int { cell.n=2; return cell.n; } pub fn main()->Int { let cell:Cell=Cell {n:1}; return change(&cell); }"),
        ("non scalar field mutation", "module Main; record Cell { data:Bytes; } pub fn main()->Int { let cell:Cell=Cell {data:\"a\"}; cell.data=\"b\"; return 0; }"),
        ("temporary field mutation", "module Main; record Cell { n:Int; } fn make()->Cell { return Cell {n:1}; } pub fn main()->Int { make().n=2; return 0; }"),
        ("process field mutation", "module Main; fn change(p:Process)->Int { p.status=1; return 0; } pub fn main()->Int { return 0; }"),
        ("scalar field type mismatch", "module Main; record Cell { n:Int; } pub fn main()->Int { let cell:Cell=Cell {n:1}; cell.n=true; return 0; }"),
        ("rhs consumes field assignment root", "module Main; record Cell { n:Int; } fn consume(cell:Cell)->Int { return cell.n; } pub fn main()->Int { let cell:Cell=Cell {n:1}; cell.n=consume(cell); return 0; }"),
        ("unknown record field mutation", "module Main; record Cell { n:Int; } pub fn main()->Int { let cell:Cell=Cell {n:1}; cell.missing=2; return 0; }"),
    ];
    for (label, src) in cases {
        let path = s.file("Main.ral", src);
        s.compile(&path).expect_err(label);
    }
    assert!(!is_source("type Num = Int[0,9];"));
    assert!(is_source("// leading comment\n module Main; @broken body"));
}

#[test]
fn exhausted_loop_is_an_explicit_resource_failure() {
    let s = Scratch::new();
    let path = s.file(
        "Main.ral",
        "module Main; pub fn main()->Int { loop 2 { continue; } return 0; }",
    );
    let generated = s.compile(&path).unwrap();
    let crate_dir = s.0.join("loopcrate");
    std::fs::create_dir(&crate_dir).unwrap();
    std::fs::create_dir(crate_dir.join("src")).unwrap();
    std::fs::write(crate_dir.join("Cargo.toml"),"[package]\nname=\"loop_resource\"\nversion=\"0.1.0\"\nedition=\"2021\"\n[workspace]\n[dependencies]\nring=\"=0.17.14\"\nlibc=\"=0.2.191\"\n").unwrap();
    std::fs::write(crate_dir.join("src/main.rs"), generated).unwrap();
    std::fs::write(crate_dir.join("src/host.rs"), host_source()).unwrap();
    let build = std::process::Command::new("cargo")
        .args(["build", "--quiet", "--offline", "--manifest-path"])
        .arg(crate_dir.join("Cargo.toml"))
        .env_remove("CARGO_TARGET_DIR")
        .output()
        .unwrap();
    assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
    let result = std::process::Command::new(crate_dir.join("target/debug/loop_resource"))
        .env("RAL_CORE_SOURCE_ROOT", &s.0)
        .env("RAL_CORE_OUTPUT_ROOT", &crate_dir)
        .output()
        .unwrap();
    assert_eq!(
        result.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, b"");
}

#[test]
fn bounded_byte_range_append_preserves_contents_and_rejects_invalid_ranges() {
    let s = Scratch::new();
    let source=s.file("Main.ral",r#"module Main;
pub fn main()->Int {
    let input:Bytes="abcdef";
    let out:Bytes=bytes(3);
    push_to(&mut out,97);
    let mode:Bytes=arg(1,32);
    if equal(&mode,"capacity") { append_bytes_to(&mut out,&input,0,3); write(out); return 0; }
    if equal(&mode,"range") { append_bytes_to(&mut out,&input,5,2); write(out); return 0; }
    if equal(&mode,"negative") { append_bytes_to(&mut out,&input,-1,0); write(out); return 0; }
    if equal(&mode,"negative-length") { append_bytes_to(&mut out,&input,0,-1); write(out); return 0; }
    if equal(&mode,"overflow") { append_bytes_to(&mut out,&input,9223372036854775807,9223372036854775807); write(out); return 0; }
    if equal(&mode,"empty") {
        if append_bytes_to(&mut out,&input,6,0) != 1 { return 11; }
    } else if equal(&mode,"zero") {
        let zero:Bytes=bytes(0);
        if append_bytes_to(&mut zero,&input,6,0) != 0 { return 12; }
        write(zero); return 0;
    } else {
        if append_bytes_to(&mut out,&input,2,2) != 3 { return 13; }
    }
    if !equal(&input,"abcdef") { return 14; }
    write(out); return 0;
}
"#);
    let generated = s.compile(&source).unwrap();
    let directory = s.0.join("native");
    std::fs::create_dir_all(directory.join("src")).unwrap();
    std::fs::write(directory.join("Cargo.toml"),"[package]\nname=\"byte_append\"\nversion=\"0.1.0\"\nedition=\"2021\"\n[workspace]\n[dependencies]\nring=\"=0.17.14\"\nlibc=\"=0.2.191\"\n").unwrap();
    std::fs::write(directory.join("src/main.rs"), generated).unwrap();
    std::fs::write(directory.join("src/host.rs"), host_source()).unwrap();
    let build = std::process::Command::new("cargo")
        .args(["build", "--quiet", "--offline", "--manifest-path"])
        .arg(directory.join("Cargo.toml"))
        .env_remove("CARGO_TARGET_DIR")
        .output()
        .unwrap();
    assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
    for (mode, code, stdout) in [
        ("valid", 0, b"acd".as_slice()),
        ("empty", 0, b"a".as_slice()),
        ("zero", 0, b"".as_slice()),
        ("capacity", 1, b"".as_slice()),
        ("range", 1, b"".as_slice()),
        ("negative", 1, b"".as_slice()),
        ("negative-length", 1, b"".as_slice()),
        ("overflow", 1, b"".as_slice()),
    ] {
        let result = std::process::Command::new(directory.join("target/debug/byte_append"))
            .arg(mode)
            .output()
            .unwrap();
        assert_eq!(
            result.status.code(),
            Some(code),
            "{mode}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(result.stdout, stdout, "{mode}");
    }
}
