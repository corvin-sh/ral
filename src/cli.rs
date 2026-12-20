//! Command-line front end: argument parsing, receipt placement, diagnostics and exit codes.
//!
//! Exit codes: 0 accepted, 1 rejected (parse, type or proof error), 2 usage error,
//! 3 environment error (missing z3/cargo/python3, unreadable input, I/O).

use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};
use std::{env, fs};

use clap::{Args, Parser, Subcommand, ValueEnum};
use serde_json::{json, Map, Value};

pub const PYTHON: &str = "python3";

const VERSION: &str = concat!(env!("CARGO_PKG_VERSION"), " (", env!("RAL_GIT_SHA"), ")");

const AFTER_HELP: &str = "\
Exit codes:
  0  accepted (and built, for `build`)
  1  rejected: parse, type or proof error
  2  usage error
  3  environment error: z3, cargo or python3 missing, unreadable input, I/O failure

Requirements: `check` needs z3 on PATH; `build` also needs cargo and a C toolchain with SQLite.
Proof receipts go to ./.ral/receipts/ unless --receipts or --no-receipts is given
(environment variable RAL_RECEIPTS_DIR sets the default directory).";

#[derive(Parser)]
#[command(name = "ralc", version = VERSION, about = "Compiler for RAL: programs that cannot be proved correct do not compile.",
          after_help = AFTER_HELP, arg_required_else_help = true, propagate_version = true)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Type-check and prove a program; produces no binary.
    Check {
        /// Path to the .ral source file.
        source: PathBuf,
        #[command(flatten)]
        options: Options,
        /// Write proof receipts under DIR (default ./.ral/receipts).
        #[arg(long, value_name = "DIR", conflicts_with = "no_receipts")]
        receipts: Option<PathBuf>,
        /// Do not keep proof receipts.
        #[arg(long)]
        no_receipts: bool,
    },
    /// Check, prove and compile a program to a native binary (keeps BINARY.build/).
    Build {
        /// Path to the .ral source file.
        source: PathBuf,
        /// Output binary path.
        #[arg(short, long, value_name = "BINARY")]
        output: PathBuf,
        #[command(flatten)]
        options: Options,
    },
    /// Forward proof-package commands to the pinned Python RPP driver.
    Proof {
        #[arg(required = true, num_args = 1.., trailing_var_arg = true, allow_hyphen_values = true)]
        args: Vec<std::ffi::OsString>,
    },
    /// Print the compiler version.
    Version,
}

#[derive(Args)]
struct Options {
    /// Also check that the generated Rust matches the restricted scalar template.
    #[arg(long)]
    validate_lowering: bool,
    /// Also run the Lean scalar-lowering certificate (implies --validate-lowering; requires python3).
    #[arg(long)]
    certify_scalar: bool,
    /// Export typed integer, enum and Bool verification conditions to proofs/typed-vc.json.
    #[arg(long)]
    typed_evidence: bool,
    /// Package the retained typed evidence at PATH after a successful check or build.
    #[arg(long, value_name = "PATH")]
    rpp: Option<PathBuf>,
    /// Build a core executable with an opt-in --ral-seq-layout-v1 report.
    #[arg(long)]
    seq_layout: bool,
    /// Lower ordered Core mutations and retain replayable, field-sensitive function write contracts.
    #[arg(long, conflicts_with = "seq_layout")]
    proof_native: bool,
    /// Output format for results and diagnostics.
    #[arg(long, value_enum, default_value_t = Format::Text)]
    format: Format,
    /// Include the raw solver model with counterexamples.
    #[arg(short, long)]
    verbose: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, ValueEnum)]
enum Format {
    Text,
    Json,
}

/// Stable diagnostic codes; listed in docs/reference/errors.md.
#[derive(Clone, Copy)]
enum Code {
    Parse,
    Check,
    Unproved,
    Vacuous,
    Solver,
    Lowering,
    Backend,
    Environment,
}

impl Code {
    fn id(self) -> &'static str {
        match self {
            Code::Parse => "RAL0001",
            Code::Check => "RAL0002",
            Code::Unproved => "RAL0100",
            Code::Vacuous => "RAL0101",
            Code::Solver => "RAL0102",
            Code::Lowering => "RAL0103",
            Code::Backend => "RAL0200",
            Code::Environment => "RAL0300",
        }
    }

    fn exit(self) -> i32 {
        if matches!(self, Code::Environment) {
            3
        } else {
            1
        }
    }

    fn help(self) -> Option<&'static str> {
        match self {
            Code::Unproved => Some("add a `require` guard or tighten a type range so the obligation holds for every input; the counterexample shows one input that breaks it"),
            Code::Vacuous => Some("the guards or invariants here can never all hold, so the specification proves nothing; relax them"),
            Code::Solver => Some("the solver could not decide this obligation; simplify the expression or split the transition"),
            _ => None,
        }
    }

    fn classify(message: &str, phase: Code) -> Code {
        let has = |needle: &str| message.contains(needle);
        if has("unproved obligation") {
            Code::Unproved
        } else if has("vacuous specification") {
            Code::Vacuous
        } else if has("solver process timeout")
            || has("solver returned")
            || has("solver failure")
            || has("malformed SAT model")
        {
            Code::Solver
        } else if has("cannot launch")
            || has("cannot execute")
            || has("cannot identify")
            || has("not found in PATH")
            || has("(os error")
        {
            Code::Environment
        } else if has("native build failed") || has("core Rust backend failed") {
            Code::Backend
        } else {
            phase
        }
    }
}

struct Diagnostic {
    code: Code,
    file: PathBuf,
    line: Option<usize>,
    col: Option<usize>,
    message: String,
    obligation: Option<String>,
    counterexample: Vec<(String, String)>,
    receipt: Option<String>,
    extra: Vec<String>,
}

impl Diagnostic {
    fn new(file: &Path, raw: &str, phase: Code, source: Option<&str>) -> Self {
        let code = Code::classify(raw, phase);
        let mut lines = raw.lines();
        let head = lines.next().unwrap_or("").to_owned();
        let (line, message) = match head.strip_prefix("line ").and_then(|rest| rest.split_once(": ")) {
            Some((n, rest)) if n.parse::<usize>().is_ok() => (n.parse().ok(), rest.to_owned()),
            _ => (None, head),
        };
        let col = line
            .and_then(|n: usize| source?.lines().nth(n.checked_sub(1)?))
            .map(|text| text.len() - text.trim_start().len() + 1)
            .or(line.map(|_| 1));
        let obligation = message
            .strip_suffix(": unproved obligation")
            .or_else(|| message.strip_suffix(": unsatisfiable domain (vacuous specification)"))
            .map(str::to_owned);
        let mut counterexample = Vec::new();
        let mut receipt = None;
        let mut extra = Vec::new();
        for rest in lines {
            if let Some(model) = rest.strip_prefix("counterexample: ") {
                counterexample = model
                    .split(", ")
                    .filter_map(|pair| pair.split_once(" = "))
                    .map(|(k, v)| (k.to_owned(), v.to_owned()))
                    .collect();
            } else if let Some(path) = rest.strip_prefix("receipt: ") {
                receipt = Some(path.to_owned());
            } else {
                extra.push(rest.to_owned());
            }
        }
        Diagnostic {
            code,
            file: file.to_path_buf(),
            line,
            col,
            message,
            obligation,
            counterexample,
            receipt,
            extra,
        }
    }

    fn render(&self, source: Option<&str>) -> String {
        let mut out = String::new();
        let location = match (self.line, self.col) {
            (Some(l), Some(c)) => format!("{}:{l}:{c}", self.file.display()),
            _ => self.file.display().to_string(),
        };
        out.push_str(&format!("{location}: error[{}]: {}\n", self.code.id(), self.message));
        if let (Some(line), Some(col), Some(text)) = (
            self.line,
            self.col,
            self.line.and_then(|n: usize| source?.lines().nth(n.checked_sub(1)?)),
        ) {
            let gutter = " ".repeat(line.to_string().len());
            let width = text[col - 1..].split_whitespace().next().map_or(1, str::len).max(1);
            out.push_str(&format!(
                "{gutter} |\n{line} | {text}\n{gutter} | {}{}\n",
                " ".repeat(col - 1),
                "^".repeat(width)
            ));
        }
        for line in &self.extra {
            out.push_str(&format!("  {line}\n"));
        }
        if !self.counterexample.is_empty() {
            let model = self
                .counterexample
                .iter()
                .map(|(k, v)| format!("{k} = {v}"))
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&format!("  = counterexample: {model}\n"));
        }
        if let Some(help) = self.code.help() {
            out.push_str(&format!("  = help: {help}\n"));
        }
        if let Some(receipt) = &self.receipt {
            out.push_str(&format!("  = receipt: {receipt}\n"));
        }
        out
    }

    fn json(&self) -> Value {
        let counterexample = if self.counterexample.is_empty() {
            Value::Null
        } else {
            Value::Object(
                self.counterexample
                    .iter()
                    .map(|(k, v)| (k.clone(), json!(v)))
                    .collect::<Map<_, _>>(),
            )
        };
        let mut message = self.message.clone();
        for line in &self.extra {
            message.push('\n');
            message.push_str(line);
        }
        json!({
            "type": "diagnostic", "code": self.code.id(), "severity": "error",
            "file": self.file, "line": self.line, "col": self.col, "message": message,
            "obligation": self.obligation, "counterexample": counterexample, "receipt": self.receipt,
        })
    }
}

fn on_path(program: &str) -> bool {
    env::var_os("PATH").is_some_and(|paths| {
        env::split_paths(&paths).any(|dir| {
            let candidate = dir.join(program);
            fs::metadata(&candidate).is_ok_and(|m| m.is_file())
        })
    })
}

fn require_tool(program: &str, hint: &str) -> Result<(), String> {
    if on_path(program) {
        Ok(())
    } else {
        Err(format!("{program} not found in PATH; {hint}"))
    }
}

fn stamp() -> u128 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_nanos())
}

struct Outcome {
    receipts: Option<PathBuf>,
    keep_receipts: bool,
    output: Option<PathBuf>,
    rpp: Option<Value>,
}

pub fn run() -> i32 {
    let cli = match Cli::try_parse() {
        Ok(cli) => cli,
        Err(error) => {
            let _ = error.print();
            return if error.use_stderr() { 2 } else { 0 };
        }
    };
    let (source, binary, options, receipts_dir, no_receipts) = match cli.command {
        Command::Version => {
            println!("ralc {VERSION}");
            return 0;
        }
        Command::Proof { args } => return crate::rpp::forward(&args),
        Command::Check {
            source,
            options,
            receipts,
            no_receipts,
        } => (source, None, options, receipts, no_receipts),
        Command::Build {
            source,
            output,
            options,
        } => (source, Some(output), options, None, false),
    };
    crate::verify::VERBOSE.store(options.verbose, std::sync::atomic::Ordering::Relaxed);
    let json_mode = options.format == Format::Json;
    let text = fs::read_to_string(&source);
    let source_text = text.as_ref().ok().map(String::as_str);
    let mut outcome = Outcome {
        receipts: None,
        keep_receipts: !no_receipts,
        output: binary.clone(),
        rpp: None,
    };
    let result = match &text {
        Err(e) => Err((Code::Environment, format!("cannot read {}: {e}", source.display()))),
        Ok(text) => execute(&source, text, binary, &options, receipts_dir, no_receipts, &mut outcome),
    };
    let receipts = outcome.receipts.clone().filter(|_| outcome.keep_receipts);
    if !outcome.keep_receipts {
        if let Some(dir) = &outcome.receipts {
            let _ = fs::remove_dir_all(dir);
        }
    }
    let exit = match &result {
        Ok(()) => 0,
        Err((code, message)) => {
            let mut diagnostic = Diagnostic::new(&source, message, *code, source_text);
            if !outcome.keep_receipts {
                diagnostic.receipt = None;
            }
            if json_mode {
                println!("{}", diagnostic.json());
            } else {
                eprint!("{}", diagnostic.render(source_text));
            }
            diagnostic.code.exit()
        }
    };
    if json_mode {
        let status = match exit {
            0 => "accepted",
            1 => "rejected",
            _ => "error",
        };
        let mut result = json!({
            "type": "result", "status": status, "exit_code": exit, "file": source,
            "output": outcome.output.filter(|_| exit == 0), "receipts": receipts,
        });
        if let Some(package) = outcome.rpp {
            result["rpp"] = package;
        }
        println!("{result}");
    } else {
        if exit == 0 {
            match &outcome.output {
                Some(binary) => println!("built {}", binary.display()),
                None => println!("checked {}", source.display()),
            }
        }
        if let Some(dir) = &receipts {
            eprintln!("receipts: {}", dir.display());
        }
    }
    exit
}

#[allow(clippy::too_many_arguments)]
fn execute(
    source: &Path,
    text: &str,
    binary: Option<PathBuf>,
    options: &Options,
    receipts_dir: Option<PathBuf>,
    no_receipts: bool,
    outcome: &mut Outcome,
) -> Result<(), (Code, String)> {
    let env_error = |e: String| (Code::Environment, e);
    let validate_lowering = options.validate_lowering || options.certify_scalar;
    let name = source
        .file_name()
        .map_or_else(|| "source".into(), |n| n.to_string_lossy().into_owned());
    let directory = match &binary {
        Some(binary) => crate::suffix(binary, ".build"),
        None => {
            let root = if no_receipts {
                env::temp_dir().join("ralc")
            } else {
                receipts_dir
                    .or_else(|| env::var_os("RAL_RECEIPTS_DIR").map(PathBuf::from))
                    .unwrap_or_else(|| PathBuf::from(".ral/receipts"))
            };
            root.join(format!("{name}.check-{}-{}", std::process::id(), stamp()))
        }
    };
    if binary.is_some() {
        outcome.keep_receipts = true;
    }
    if options.proof_native && (no_receipts || !crate::core::is_source(text)) {
        return Err((
            Code::Check,
            "--proof-native requires executable Core and retained receipts".into(),
        ));
    }
    if options.seq_layout && (binary.is_none() || !crate::core::is_source(text)) {
        return Err((
            Code::Check,
            "--seq-layout requires `build` and an executable core module".into(),
        ));
    }
    if let (Some(package), Some(out)) = (&options.rpp, &binary) {
        let destination = |path: &Path| -> Result<PathBuf, String> {
            let parent = path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            Ok(parent
                .canonicalize()
                .map_err(|e| e.to_string())?
                .join(path.file_name().ok_or("missing output name")?))
        };
        if destination(package).map_err(env_error)? == destination(out).map_err(env_error)? {
            return Err((Code::Check, "--rpp must differ from the binary output".into()));
        }
    }
    if options.rpp.is_some() && no_receipts {
        return Err((Code::Check, "--rpp requires retained receipts".into()));
    }
    if options.rpp.is_some() && crate::core::is_source(text) {
        return Err((Code::Check, "--rpp requires an API program".into()));
    }
    if options.typed_evidence && (no_receipts || crate::core::is_source(text)) {
        return Err((
            Code::Check,
            "--typed-evidence requires an API program and retained receipts".into(),
        ));
    }
    if crate::core::is_source(text) {
        if validate_lowering {
            return Err((
                Code::Check,
                "scalar lowering certificates do not cover executable core modules".into(),
            ));
        }
        require_tool("cargo", "install Rust from https://rustup.rs").map_err(env_error)?;
        outcome.receipts = Some(directory.clone());
        return crate::core_driver::execute(
            source,
            text,
            binary,
            &directory,
            options.seq_layout,
            options.proof_native,
        )
        .map_err(|e| (Code::classify(&e, Code::Check), e));
    }
    let program = crate::parser::parse(text).map_err(|e| (Code::classify(&e, Code::Parse), e))?;
    require_tool("z3", "install with `brew install z3` or `apt install z3`").map_err(env_error)?;
    if binary.is_some() {
        require_tool("cargo", "install Rust from https://rustup.rs").map_err(env_error)?;
    }
    if options.certify_scalar {
        require_tool(
            PYTHON,
            "--certify-scalar runs the Lean certificate checker through python3; install python3",
        )
        .map_err(env_error)?;
    }
    if options.rpp.is_some() {
        crate::rpp::script().map_err(env_error)?;
        require_tool(PYTHON, "--rpp requires python3").map_err(env_error)?;
    }
    outcome.receipts = Some(directory.clone());
    crate::pipeline(
        text,
        &program,
        &directory,
        binary.clone(),
        validate_lowering,
        options.certify_scalar,
        options.typed_evidence || options.rpp.is_some(),
        options.rpp.is_none(),
    )
    .map_err(|e| {
        let phase = if validate_lowering && !e.contains("line ") {
            Code::Lowering
        } else {
            Code::Check
        };
        (Code::classify(&e, phase), e)
    })?;
    if let Some(package) = &options.rpp {
        let evidence = directory.join("proofs/typed-vc.json");
        // The freshly built binary stays in its build directory until packaging
        // succeeds; an existing output at the requested path remains untouched.
        let artifact = binary.as_ref().map(|_| directory.join("target/release/ral-app"));
        match crate::rpp::pack(source, &evidence, package, artifact.as_deref()) {
            Ok(result) => outcome.rpp = Some(result),
            Err((result, message)) => {
                outcome.rpp = Some(result);
                return Err((Code::Check, message));
            }
        }
        if let Some(binary) = binary {
            crate::install_binary(&directory, &binary).map_err(env_error)?;
        }
    }
    Ok(())
}
