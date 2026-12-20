mod evidence;

use crate::ast::*;
use std::collections::{HashMap, HashSet};
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ty {
    Bool,
    Named(usize),
    Literal,
}

#[derive(Clone)]
enum Value {
    Scalar {
        term: String,
        ty: Ty,
    },
    // Each case has a recursively typed payload; absence means unreachable
    // for this symbolic branch, never an i64 sentinel.
    Sum {
        tag: String,
        payloads: Vec<Option<Value>>,
        ty: Ty,
    },
    Record {
        fields: Vec<Value>,
        ty: Ty,
    },
    Collection {
        elements: Vec<(i64, Option<i64>)>,
        ty: Ty,
    },
    Joined {
        rows: Vec<(i64, i64, i64)>,
        ty: Ty,
    },
    BoundedCollection(CollectionBounds),
    // Native-order slots with guarded occupancy. Only a bounded content-proof
    // profile is expanded into SMT; other existing collection uses remain bounded.
    SymbolicCollection {
        slots: Vec<CollectionSlot>,
        length: Option<String>,
        ty: Ty,
    },
    // Legacy bounded-only find/fold results may be returned but cannot be
    // inspected in a proof; fold safety still needs the static prefix envelope.
    BoundedOutput {
        ty: Ty,
    },
}

#[derive(Clone)]
struct CollectionSlot {
    active: String,
    key: String,
    value: Option<String>,
}

// Conservative upper cardinality for an owned, nominal pure collection.
// Concrete constructors retain their exact values in Value::Collection.
#[derive(Clone, Copy)]
struct CollectionBounds {
    ty: Ty,
    upper: usize,
}

// A 4096-slot SMT unrolling through nested calls would exceed the solver's
// finite execution budget. This is a proof-resource limit, not a value limit.
const CONTENT_PROOF_SLOTS: usize = 32;

impl Value {
    fn ty(&self) -> Ty {
        match self {
            Self::Scalar { ty, .. }
            | Self::Sum { ty, .. }
            | Self::Record { ty, .. }
            | Self::Collection { ty, .. }
            | Self::Joined { ty, .. }
            | Self::SymbolicCollection { ty, .. }
            | Self::BoundedOutput { ty } => *ty,
            Self::BoundedCollection(bounds) => bounds.ty,
        }
    }

    fn scalar(&self) -> Result<&str, String> {
        match self {
            Self::Scalar { term, .. } => Ok(term),
            Self::Sum { .. } => Err("sum value requires exhaustive match".to_owned()),
            Self::Record { .. } => Err("record value requires a named field projection".to_owned()),
            Self::Collection { .. }
            | Self::Joined { .. }
            | Self::BoundedCollection(_)
            | Self::SymbolicCollection { .. }
            | Self::BoundedOutput { .. } => {
                Err("opaque collection result cannot be used as a scalar proof premise".to_owned())
            }
        }
    }
}
#[derive(Clone, PartialEq, Eq)]
enum ResultPath {
    Field(String),
    Case(String),
}

// Result obligations are attached to values, not to syntactic parameter uses.
// An origin survives projections, constructors and pure calls until an
// exhaustive match observes it or the entire containing value is delivered.
#[derive(Clone)]
struct ResultObligation {
    origin: usize,
    path: Vec<ResultPath>,
}

#[derive(Clone)]
struct ResultFlow {
    vars: HashMap<String, Vec<ResultObligation>>,
    active: HashSet<usize>,
    fresh: HashSet<usize>,
    handled: HashSet<usize>,
    value: Vec<ResultObligation>,
    truth: Option<bool>,
}

struct ResultAnalysis<'c, 'p> {
    checker: &'c Checker<'p>,
    next: usize,
}

struct Checker<'a> {
    program: &'a Program,
    types: HashMap<String, usize>,
    functions: HashMap<String, usize>,
    solver: Solver,
}

/// A constant collection: element type and (key, optional value) entries.
type CollectionConst = (Ty, Vec<(i64, Option<i64>)>);
/// A constant join: result type and (key, left, right) rows.
type JoinConst = (Ty, Vec<(i64, i64, i64)>);
/// Symbolic bindings: source name -> value, SMT declarations, range assumptions.
type Bindings = (HashMap<String, Value>, Vec<(String, Ty)>, Vec<String>);

struct Solver {
    directory: PathBuf,
    evidence: Option<evidence::Evidence>,
    next: usize,
    domains: Vec<usize>,
    text_types: HashSet<usize>,
    nonlinear_decimal: bool,
    /// SMT symbol -> source name (e.g. `param_0` -> `q`), for readable counterexamples.
    names: HashMap<String, String>,
}

/// When set, counterexamples also include the raw SMT model.
pub static VERBOSE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Parse `(define-fun NAME () SORT VALUE)` entries from a z3 model.
fn model_entries(witness: &str) -> Vec<(String, String)> {
    let mut entries = Vec::new();
    let mut rest = witness;
    while let Some(start) = rest.find("(define-fun ") {
        rest = &rest[start + "(define-fun ".len()..];
        let name: String = rest.split_whitespace().next().unwrap_or("").to_owned();
        // Body after `()` and the sort; value runs to the matching close paren.
        let Some(open) = rest.find("()") else { break };
        let after = rest[open + 2..].trim_start();
        let sort_end = after.find(char::is_whitespace).unwrap_or(after.len());
        let body = &after[sort_end..];
        let mut depth = 0i32;
        let mut end = body.len();
        for (i, c) in body.char_indices() {
            match c {
                '(' => depth += 1,
                ')' if depth == 0 => {
                    end = i;
                    break;
                }
                ')' => depth -= 1,
                _ => {}
            }
        }
        let value = body[..end].split_whitespace().collect::<Vec<_>>().join(" ");
        let value = value
            .strip_prefix("(- ")
            .and_then(|v| v.strip_suffix(')'))
            .map(|v| format!("-{v}"))
            .unwrap_or(value);
        entries.push((name, value));
        rest = &body[end..];
    }
    entries
}

impl Solver {
    fn new(root: &Path, program: &Program) -> Result<Self, String> {
        fs::create_dir_all(root).map_err(|e| format!("creating proof directory: {e}"))?;
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_nanos();
        let directory = root.join(format!("run-{}-{stamp}", std::process::id()));
        fs::create_dir(&directory).map_err(|e| format!("creating proof run: {e}"))?;
        // Retain the exact invoked solver's reported version beside every VC
        // run. This is identity evidence, not a proof that Z3 is correct.
        let version = Command::new("z3")
            .arg("-version")
            .stdin(Stdio::null())
            .output()
            .map_err(|e| format!("cannot identify trusted z3 CLI: {e}"))?;
        fs::write(directory.join("z3-version.stdout"), &version.stdout).map_err(|e| e.to_string())?;
        fs::write(directory.join("z3-version.stderr"), &version.stderr).map_err(|e| e.to_string())?;
        if !version.status.success()
            || !version.stderr.is_empty()
            || !String::from_utf8_lossy(&version.stdout).starts_with("Z3 version ")
        {
            return Err(format!("unrecognized z3 -version; receipts {}", directory.display()));
        }
        let text_types = program
            .types
            .iter()
            .enumerate()
            .filter(|(_, decl)| matches!(decl.shape, TypeShape::Text { .. } | TypeShape::Bytes { .. }))
            .map(|(i, _)| i)
            .collect();
        let nonlinear_decimal = program
            .types
            .iter()
            .any(|decl| matches!(decl.shape, TypeShape::Decimal { .. }));
        Ok(Self {
            directory,
            next: 0,
            evidence: None,
            domains: Vec::new(),
            text_types,
            nonlinear_decimal,
            names: HashMap::new(),
        })
    }

    fn execute(&self, stem: &str, script: &str) -> Result<String, String> {
        let input = self.directory.join(format!("{stem}.smt2"));
        let stdout = self.directory.join(format!("{stem}.stdout"));
        let stderr = self.directory.join(format!("{stem}.stderr"));
        fs::write(&input, script).map_err(|e| format!("writing {}: {e}", input.display()))?;
        let out = File::create(&stdout).map_err(|e| e.to_string())?;
        let err = File::create(&stderr).map_err(|e| e.to_string())?;
        let mut child = Command::new("z3")
            .arg("-smt2")
            .arg(&input)
            .stdin(Stdio::null())
            .stdout(Stdio::from(out))
            .stderr(Stdio::from(err))
            .spawn()
            .map_err(|e| {
                let message = format!("cannot execute trusted z3 CLI: {e}");
                let _ = fs::write(&stderr, &message);
                format!("{message}; receipt {}", input.display())
            })?;
        let start = Instant::now();
        let status = loop {
            match child.try_wait() {
                Ok(Some(status)) => break status,
                Ok(None) if start.elapsed() < Duration::from_secs(10) => {
                    std::thread::sleep(Duration::from_millis(10));
                }
                Ok(None) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(format!("solver process timeout; receipt {}", input.display()));
                }
                Err(e) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(format!("waiting for solver: {e}; receipt {}", input.display()));
                }
            }
        };
        let output = fs::read_to_string(&stdout).map_err(|e| e.to_string())?;
        let errors = fs::read_to_string(&stderr).map_err(|e| e.to_string())?;
        if !status.success() || !errors.trim().is_empty() || output.contains("(error") {
            return Err(format!(
                "solver failure ({status}): {errors} {output}; receipt {}",
                input.display()
            ));
        }
        Ok(output)
    }

    fn query(
        &mut self,
        label: &str,
        declarations: &[(String, Ty)],
        assumptions: &[String],
        claim: Option<&str>,
    ) -> Result<(), String> {
        self.next += 1;
        let expected_sat = claim.is_none();
        if expected_sat && self.evidence.is_none() {
            self.domains.push(self.next);
        }
        if let Some(export) = &mut self.evidence {
            export.query(self.next, label, declarations, &self.names, assumptions, claim)?;
        }
        let stem = format!("{:05}", self.next);
        let logic = if self.text_types.is_empty() && !self.nonlinear_decimal {
            "QF_LIA"
        } else {
            "ALL"
        };
        let mut script =
            format!("; {label}\n(set-logic {logic})\n(set-option :timeout 5000)\n(set-option :produce-models true)\n");
        for (name, ty) in declarations {
            let sort = if *ty == Ty::Bool {
                "Bool"
            } else if matches!(ty, Ty::Named(i) if self.text_types.contains(i)) {
                "String"
            } else {
                "Int"
            };
            script.push_str(&format!("(declare-const {name} {sort})\n"));
        }
        for premise in assumptions {
            script.push_str(&format!("(assert {premise})\n"));
        }
        if let Some(goal) = claim {
            script.push_str(&format!("(assert (not {goal}))\n"));
        }
        script.push_str("(check-sat)\n");
        let primary_len = script.len();
        let output = self.execute(&stem, &script).map_err(|e| format!("{label}: {e}"))?;
        let answer = output.trim();
        if answer != "sat" && answer != "unsat" {
            return Err(format!(
                "{label}: solver returned {answer:?}, not a proof; receipts {}",
                self.directory.display()
            ));
        }
        let mut witness = String::new();
        if answer == "sat" {
            script.push_str("(get-model)\n");
            witness = self
                .execute(&format!("{stem}-model"), &script)
                .map_err(|e| format!("{label}: {e}"))?;
            if witness.lines().next().map(str::trim) != Some("sat") || !witness.contains('(') {
                return Err(format!(
                    "{label}: malformed SAT model; receipts {}",
                    self.directory.display()
                ));
            }
        }
        if (answer == "sat") != expected_sat {
            let receipt = self.directory.join(format!("{stem}.smt2"));
            if expected_sat {
                return Err(format!(
                    "{label}: unsatisfiable domain (vacuous specification)\nreceipt: {}",
                    receipt.display()
                ));
            }
            let order: HashMap<&str, usize> = declarations
                .iter()
                .enumerate()
                .map(|(i, (n, _))| (n.as_str(), i))
                .collect();
            let mut entries = model_entries(&witness);
            entries.sort_by_key(|(n, _)| order.get(n.as_str()).copied().unwrap_or(usize::MAX));
            let counterexample = entries
                .iter()
                .map(|(n, v)| format!("{} = {v}", self.names.get(n).map(String::as_str).unwrap_or(n)))
                .collect::<Vec<_>>()
                .join(", ");
            let raw = if VERBOSE.load(std::sync::atomic::Ordering::Relaxed) {
                format!("raw model:\n{witness}")
            } else {
                String::new()
            };
            return Err(format!(
                "{label}: unproved obligation\ncounterexample: {counterexample}\n{raw}receipt: {}",
                receipt.display()
            ));
        }
        if let Some(export) = &mut self.evidence {
            export.solved(&script[..primary_len], declarations, &witness)?;
        }
        Ok(())
    }
}

fn identifier(name: &str) -> Result<(), String> {
    let mut bytes = name.bytes();
    if !matches!(bytes.next(), Some(b'a'..=b'z' | b'A'..=b'Z' | b'_'))
        || !bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_')
    {
        return Err(format!("invalid identifier {name:?}"));
    }
    if crate::parser::reserved(name) {
        return Err(format!("reserved identifier {name}"));
    }
    Ok(())
}

fn unique(set: &mut HashSet<String>, name: &str, context: &str) -> Result<(), String> {
    identifier(name)?;
    if !set.insert(name.to_owned()) {
        return Err(format!("duplicate {context}: {name}"));
    }
    Ok(())
}

fn numeral(value: i64) -> String {
    if value < 0 {
        format!("(- {})", -(value as i128))
    } else {
        value.to_string()
    }
}

// Model byte strings as a sequence of Unicode code points 0..255. This is
// injective on byte arrays, including malformed UTF-8; Text constructors
// supply the separate UTF-8 provenance from a decoded source literal.
fn smt_bytes(bytes: &[u8]) -> String {
    match bytes {
        [] => "\"\"".to_owned(),
        [one] => format!("(str.from_code {one})"),
        _ => format!(
            "(str.++ {})",
            bytes
                .iter()
                .map(|b| format!("(str.from_code {b})"))
                .collect::<Vec<_>>()
                .join(" ")
        ),
    }
}

fn signed_constant(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(_) => true,
        ExprKind::Unary { op: UnaryOp::Neg, expr } => matches!(expr.kind, ExprKind::Int(_)),
        _ => false,
    }
}

impl<'a> Checker<'a> {
    fn ty(&self, name: &str) -> Result<Ty, String> {
        if name == "Bool" {
            return Ok(Ty::Bool);
        }
        self.types
            .get(name)
            .copied()
            .map(Ty::Named)
            .ok_or_else(|| format!("unknown type {name}"))
    }

    fn integer_numeric(&self, ty: Ty) -> bool {
        ty == Ty::Literal
            || matches!(ty, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::Range { .. }))
    }

    fn numeric(&self, ty: Ty) -> bool {
        self.integer_numeric(ty)
            || matches!(ty, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::Decimal { .. } | TypeShape::BigInt { .. }))
    }

    fn unify(&self, left: Ty, right: Ty) -> Result<Ty, String> {
        if left == right {
            return Ok(left);
        }
        if left == Ty::Literal && self.integer_numeric(right) {
            return Ok(right);
        }
        if right == Ty::Literal && self.integer_numeric(left) {
            return Ok(left);
        }
        Err(format!("nominal type mismatch: {left:?} versus {right:?}"))
    }

    fn binary_type(&self, op: BinaryOp, left: Ty, right: Ty, a: &Expr, b: &Expr) -> Result<Ty, String> {
        if op == BinaryOp::Mul {
            if matches!(left, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::BigInt { .. }))
                && right == Ty::Literal
                && signed_constant(b)
            {
                return Ok(left);
            }
            if matches!(right, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::BigInt { .. }))
                && left == Ty::Literal
                && signed_constant(a)
            {
                return Ok(right);
            }
        }
        self.unify(left, right)
    }

    fn sum(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::Option(_) | TypeShape::Result { .. } | TypeShape::Variant(_)))
    }
    fn contains_sum(&self, ty: Ty) -> bool {
        let Ty::Named(i) = ty else {
            return false;
        };
        match &self.program.types[i].shape {
            TypeShape::Option(_) | TypeShape::Result { .. } | TypeShape::Variant(_) => true,
            TypeShape::Record { fields, .. } => fields
                .iter()
                .any(|field| self.contains_sum(self.ty(&field.ty).expect("validated field type"))),
            _ => false,
        }
    }

    fn record_field(&self, ty: Ty, field: &str) -> Result<(usize, Ty), String> {
        let Ty::Named(i) = ty else {
            return Err("field projection requires a named record".to_owned());
        };
        let TypeShape::Record { fields, .. } = &self.program.types[i].shape else {
            return Err("field projection requires a named record".to_owned());
        };
        let (index, declared) = fields
            .iter()
            .enumerate()
            .find(|(_, f)| f.name == field)
            .ok_or_else(|| format!("unknown record field {field}"))?;
        Ok((index, self.ty(&declared.ty)?))
    }

    fn fields(
        &self,
        fields: &[Field],
        context: &str,
        sql: bool,
        allow_sum: bool,
    ) -> Result<HashMap<String, Ty>, String> {
        let mut names = HashSet::new();
        let mut folded = HashSet::new();
        let mut vars = HashMap::new();
        if sql {
            folded.insert("id".to_owned());
        }
        for field in fields {
            unique(&mut names, &field.name, context).map_err(|e| format!("line {}: {e}", field.line))?;
            if sql && !folded.insert(field.name.to_ascii_lowercase()) {
                return Err(format!(
                    "line {}: SQLite field case collision or reserved id: {}",
                    field.line, field.name
                ));
            }
            let ty = self.ty(&field.ty).map_err(|e| format!("line {}: {e}", field.line))?;
            if matches!(ty, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::Collection { .. }))
                && context != "pure parameter"
            {
                return Err(format!("line {}: collection fields need a native collection wire ABI; only pure function parameters are supported", field.line));
            }
            if matches!(ty, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::Secret { .. })) {
                return Err(format!(
                    "line {}: Secret cannot enter ordinary function, record, HTTP, SQLite or route fields",
                    field.line
                ));
            }
            if !allow_sum && self.contains_sum(ty) {
                return Err(format!(
                    "line {}: compound type {} requires the typed value ABI",
                    field.line, field.ty
                ));
            }
            vars.insert(field.name.clone(), ty);
        }
        Ok(vars)
    }

    fn collection_shape(&self, ty: Ty) -> Result<(CollectionKind, Ty, Option<Ty>, usize), String> {
        let Ty::Named(i) = ty else {
            return Err("collection requires a declared nominal type".into());
        };
        let TypeShape::Collection {
            kind,
            key,
            value,
            capacity,
        } = &self.program.types[i].shape
        else {
            return Err("collection operation requires a declared Seq, Set or Map type".into());
        };
        Ok((
            *kind,
            self.ty(key)?,
            value.as_ref().map(|v| self.ty(v)).transpose()?,
            *capacity,
        ))
    }

    // Preserve exact concrete evaluation for existing pure constructors and
    // zero-argument calls. Parameterized values use upper cardinality instead:
    // a single successful example cannot establish a universal capacity bound.
    fn collection_const(&self, expr: &Expr) -> Result<CollectionConst, String> {
        self.collection_const_at(expr, 0)
    }

    fn collection_const_at(&self, expr: &Expr, depth: usize) -> Result<CollectionConst, String> {
        if depth > self.program.functions.len() + self.program.types.len() + 64 {
            return Err(format!(
                "line {}: recursive collection composition is forbidden",
                expr.line
            ));
        }
        let literal = |expr: &Expr| match expr.kind {
            ExprKind::Int(value) => Ok(value),
            _ => Err(format!(
                "line {}: collection item/operand must be a checked integer literal",
                expr.line
            )),
        };
        match &expr.kind {
            ExprKind::Collection { ty, items } => {
                let ty = self.ty(ty)?;
                let (kind, key, value, capacity) = self.collection_shape(ty)?;
                if kind == CollectionKind::Seq
                    && !matches!(key, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::Range { .. }))
                {
                    return Err("joined row values can only be produced by join".into());
                }
                if items.len() > capacity {
                    return Err(format!("line {}: collection capacity exceeded", expr.line));
                }
                let mut elements = Vec::with_capacity(items.len());
                for (item, payload) in items {
                    let k = literal(item)?;
                    let Ty::Named(ki) = key else { unreachable!() };
                    let TypeShape::Range { min, max } = self.program.types[ki].shape else {
                        return Err("collection key must be bounded nominal Int".into());
                    };
                    if k < min || k > max {
                        return Err(format!("line {}: collection key outside nominal range", item.line));
                    }
                    let v = match (value, payload) {
                        (Some(Ty::Named(vi)), Some(payload)) => {
                            let v = literal(payload)?;
                            let TypeShape::Range { min, max } = self.program.types[vi].shape else {
                                return Err("collection value must be bounded nominal Int".into());
                            };
                            if v < min || v > max {
                                return Err(format!("line {}: collection value outside nominal range", payload.line));
                            }
                            Some(v)
                        }
                        (None, None) => None,
                        _ => {
                            return Err(format!(
                                "line {}: map items need key/value pairs, Seq/Set need elements",
                                item.line
                            ))
                        }
                    };
                    elements.push((k, v));
                }
                if kind != CollectionKind::Seq {
                    elements.sort_unstable_by_key(|entry| entry.0);
                    if elements.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                        return Err(format!("line {}: duplicate Set item or Map key", expr.line));
                    }
                }
                Ok((ty, elements))
            }
            ExprKind::CollectionOp {
                op,
                result,
                source,
                other,
                args,
            } => {
                let (ty, mut elements) = self.collection_const_at(source, depth + 1)?;
                let (kind, key, value, capacity) = self.collection_shape(ty)?;
                if result.is_some() && !matches!(op, CollectionOp::Find | CollectionOp::Fold | CollectionOp::Group) {
                    return Err(format!(
                        "line {}: result type only applies to find/fold/group",
                        expr.line
                    ));
                }
                if *op == CollectionOp::Join {
                    return Err(format!(
                        "line {}: joined result requires a declared Seq of key/left/right records",
                        expr.line
                    ));
                }
                if other.is_some() {
                    return Err(format!("line {}: right collection only applies to join", expr.line));
                }
                let expected = if *op == CollectionOp::Add && kind == CollectionKind::Map {
                    2
                } else if matches!(
                    op,
                    CollectionOp::Add | CollectionOp::Remove | CollectionOp::Find | CollectionOp::Filter
                ) {
                    1
                } else {
                    0
                };
                if args.len() != expected {
                    return Err(format!("line {}: wrong collection operand count", expr.line));
                }
                let mut values = Vec::with_capacity(args.len());
                for (i, arg) in args.iter().enumerate() {
                    let n = literal(arg)?;
                    let t = if i == 1 { value.ok_or("map value missing")? } else { key };
                    let Ty::Named(ti) = t else { unreachable!() };
                    let TypeShape::Range { min, max } = self.program.types[ti].shape else {
                        unreachable!()
                    };
                    if n < min || n > max {
                        return Err(format!("line {}: collection operand outside nominal range", arg.line));
                    }
                    values.push(n);
                }
                match op {
                    CollectionOp::Add => {
                        let entry = (values[0], values.get(1).copied());
                        if kind == CollectionKind::Seq {
                            if elements.len() == capacity {
                                return Err(format!("line {}: collection capacity exceeded", expr.line));
                            }
                            elements.push(entry);
                        } else {
                            match elements.binary_search_by_key(&entry.0, |e| e.0) {
                                Ok(i) if kind == CollectionKind::Map => elements[i] = entry,
                                Ok(_) => (),
                                Err(i) if elements.len() < capacity => elements.insert(i, entry),
                                Err(_) => return Err(format!("line {}: collection capacity exceeded", expr.line)),
                            }
                        }
                    }
                    CollectionOp::Remove => {
                        if let Some(i) = elements.iter().position(|e| e.0 == values[0]) {
                            elements.remove(i);
                        }
                    }
                    CollectionOp::Filter => elements.retain(|entry| entry.0 == values[0]),
                    CollectionOp::SortAsc | CollectionOp::SortDesc => {
                        if kind != CollectionKind::Seq {
                            return Err("sort requires a Seq and explicit asc/desc order".into());
                        }
                        if *op == CollectionOp::SortAsc {
                            elements.sort_unstable();
                        } else {
                            elements.sort_unstable_by(|a, b| b.cmp(a));
                        }
                    }
                    CollectionOp::Group => {
                        if kind != CollectionKind::Seq {
                            return Err("group requires Seq".into());
                        }
                        let name = result.as_ref().ok_or("group requires explicit Map result type")?;
                        let out = self.ty(name)?;
                        let (out_kind, out_key, out_value, out_capacity) = self.collection_shape(out)?;
                        if out_kind != CollectionKind::Map || out_key != key || out_capacity < elements.len() {
                            return Err(
                                "group Map must use the same nominal key and contain every input element".into(),
                            );
                        }
                        let Ty::Named(count_type) = out_value.ok_or("group Map needs count value")? else {
                            unreachable!()
                        };
                        let TypeShape::Range { min, max } = self.program.types[count_type].shape else {
                            unreachable!()
                        };
                        elements.sort_unstable_by_key(|entry| entry.0);
                        let mut groups: Vec<(i64, Option<i64>)> = Vec::new();
                        for (k, _) in elements {
                            if let Some(last) = groups.last_mut().filter(|entry| entry.0 == k) {
                                last.1 = last.1.and_then(|count| count.checked_add(1));
                            } else {
                                groups.push((k, Some(1)));
                            }
                            if !groups
                                .last()
                                .unwrap()
                                .1
                                .is_some_and(|count| min <= count && count <= max)
                            {
                                return Err("group count outside nominal range".into());
                            }
                        }
                        return Ok((out, groups));
                    }
                    CollectionOp::Find | CollectionOp::Fold => (),
                    CollectionOp::Join => unreachable!(),
                }
                Ok((ty, elements))
            }
            ExprKind::Call { name, args } if args.is_empty() => {
                let function = self
                    .program
                    .functions
                    .iter()
                    .find(|f| f.name == *name)
                    .ok_or_else(|| format!("unknown pure function {name}"))?;
                if !function.params.is_empty() {
                    return Err(format!("line {}: wrong argument count for {name}", expr.line));
                }
                self.collection_const_at(&function.body, depth + 1)
            }
            _ => Err(format!(
                "line {}: collection values must originate from bounded items or zero-argument pure functions",
                expr.line
            )),
        }
    }

    fn join_const(&self, expr: &Expr) -> Result<JoinConst, String> {
        let ExprKind::CollectionOp {
            op: CollectionOp::Join,
            result: Some(result),
            source,
            other: Some(other),
            args,
        } = &expr.kind
        else {
            return Err(format!(
                "line {}: join needs explicit result Seq and right Map",
                expr.line
            ));
        };
        if !args.is_empty() {
            return Err(format!("line {}: join accepts exactly two Maps", expr.line));
        }
        let (left_ty, left) = self.collection_const(source)?;
        let (right_ty, right) = self.collection_const(other)?;
        let (left_kind, key, left_value, _) = self.collection_shape(left_ty)?;
        let (right_kind, right_key, right_value, _) = self.collection_shape(right_ty)?;
        if left_kind != CollectionKind::Map || right_kind != CollectionKind::Map || key != right_key {
            return Err("join requires two Maps with the same nominal key".into());
        }
        let result_ty = self.ty(result)?;
        let (result_kind, result_key, result_value, cap) = self.collection_shape(result_ty)?;
        if result_kind != CollectionKind::Seq || result_value.is_some() {
            return Err("join result must be Seq of a key/left/right record".into());
        }
        let Ty::Named(row_type) = result_key else {
            unreachable!()
        };
        let TypeShape::Record { fields, invariants } = &self.program.types[row_type].shape else {
            return Err("join result element must be record".into());
        };
        if !invariants.is_empty()
            || fields.len() != 3
            || fields[0].name != "key"
            || fields[1].name != "left"
            || fields[2].name != "right"
            || self.ty(&fields[0].ty)? != key
            || self.ty(&fields[1].ty)? != left_value.ok_or("left Map value missing")?
            || self.ty(&fields[2].ty)? != right_value.ok_or("right Map value missing")?
        {
            return Err(
                "join record must have exact nominal key/left/right fields without additional invariant".into(),
            );
        }
        let mut rows = Vec::with_capacity(left.len().min(right.len()));
        let (mut l, mut r) = (0, 0);
        while l < left.len() && r < right.len() {
            match left[l].0.cmp(&right[r].0) {
                std::cmp::Ordering::Less => l += 1,
                std::cmp::Ordering::Greater => r += 1,
                std::cmp::Ordering::Equal => {
                    if rows.len() == cap {
                        return Err("joined collection capacity exceeded".into());
                    }
                    rows.push((left[l].0, left[l].1.unwrap(), right[r].1.unwrap()));
                    l += 1;
                    r += 1;
                }
            }
        }
        Ok((result_ty, rows))
    }

    fn collection_bounds(&self, expr: &Expr, vars: &HashMap<String, Ty>) -> Result<CollectionBounds, String> {
        if let Ok((ty, entries)) = self.collection_const(expr) {
            return Ok(CollectionBounds {
                ty,
                upper: entries.len(),
            });
        }
        match &expr.kind {
            ExprKind::Var(name) => {
                let ty = *vars
                    .get(name)
                    .ok_or_else(|| format!("unknown collection parameter {name}"))?;
                let (_, _, _, upper) = self.collection_shape(ty)?;
                Ok(CollectionBounds { ty, upper })
            }
            ExprKind::Collection { ty, items } => {
                let ty = self.ty(ty)?;
                let (kind, key, value, cap) = self.collection_shape(ty)?;
                if kind == CollectionKind::Seq
                    && !matches!(key, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::Range { .. }))
                {
                    return Err("joined row values can only be produced by join".into());
                }
                if items.len() > cap {
                    return Err("collection capacity exceeded".into());
                }
                for (item, payload) in items {
                    self.unify(self.infer(item, vars)?, key)?;
                    match (value, payload) {
                        (Some(expected), Some(payload)) => {
                            self.unify(self.infer(payload, vars)?, expected)?;
                        }
                        (None, None) => (),
                        _ => return Err("map requires key/value pairs, Seq/Set require elements".into()),
                    }
                }
                Ok(CollectionBounds { ty, upper: items.len() })
            }
            ExprKind::CollectionOp {
                op,
                result,
                source,
                other,
                args,
            } => {
                let src = self.collection_bounds(source, vars)?;
                let (kind, key, value, cap) = self.collection_shape(src.ty)?;
                if !matches!(key, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::Range { .. }))
                    && *op != CollectionOp::Join
                {
                    return Err("join row collections cannot use numeric collection operations".into());
                }
                if *op == CollectionOp::Join {
                    if !args.is_empty() {
                        return Err("join accepts exactly two Maps".into());
                    }
                    let rhs = self.collection_bounds(other.as_deref().ok_or("join needs a right Map")?, vars)?;
                    let (right_kind, right_key, right_value, _) = self.collection_shape(rhs.ty)?;
                    if kind != CollectionKind::Map || right_kind != CollectionKind::Map || key != right_key {
                        return Err("join requires two Maps with the same nominal key".into());
                    }
                    let out = self.ty(result.as_ref().ok_or("join requires declared result Seq")?)?;
                    let (out_kind, row, out_value, out_cap) = self.collection_shape(out)?;
                    let Ty::Named(row_id) = row else {
                        return Err("join result needs a row record".into());
                    };
                    let TypeShape::Record { fields, invariants } = &self.program.types[row_id].shape else {
                        return Err("join result needs a row record".into());
                    };
                    if out_kind != CollectionKind::Seq
                        || out_value.is_some()
                        || !invariants.is_empty()
                        || fields.len() != 3
                        || fields.iter().map(|f| f.name.as_str()).ne(["key", "left", "right"])
                        || self.ty(&fields[0].ty)? != key
                        || self.ty(&fields[1].ty)? != value.ok_or("left value missing")?
                        || self.ty(&fields[2].ty)? != right_value.ok_or("right value missing")?
                    {
                        return Err("join row requires exact nominal key/left/right fields".into());
                    }
                    let upper = src.upper.min(rhs.upper);
                    if upper > out_cap {
                        return Err("joined collection capacity exceeded".into());
                    }
                    return Ok(CollectionBounds { ty: out, upper });
                }
                if other.is_some() {
                    return Err("only join accepts a right collection".into());
                }
                if result.is_some() && !matches!(op, CollectionOp::Find | CollectionOp::Fold | CollectionOp::Group) {
                    return Err("result type only applies to find/fold/group".into());
                }
                let expected = match op {
                    CollectionOp::Add if kind == CollectionKind::Map => 2,
                    CollectionOp::Add | CollectionOp::Remove | CollectionOp::Find | CollectionOp::Filter => 1,
                    _ => 0,
                };
                if args.len() != expected {
                    return Err("wrong collection operand count".into());
                }
                for (i, arg) in args.iter().enumerate() {
                    self.unify(
                        self.infer(arg, vars)?,
                        if i == 1 { value.ok_or("missing Map value")? } else { key },
                    )?;
                }
                let upper = match op {
                    CollectionOp::Add => {
                        let next = src.upper + 1;
                        let domain = if kind == CollectionKind::Seq {
                            None
                        } else {
                            let Ty::Named(i) = key else { unreachable!() };
                            let TypeShape::Range { min, max } = self.program.types[i].shape else {
                                unreachable!()
                            };
                            Some((max as i128 - min as i128 + 1).min(usize::MAX as i128) as usize)
                        };
                        let next = next.min(domain.unwrap_or(usize::MAX));
                        if next > cap {
                            return Err("collection add may exceed capacity for a valid parameter".into());
                        }
                        next
                    }
                    CollectionOp::Remove
                    | CollectionOp::SortAsc
                    | CollectionOp::SortDesc
                    | CollectionOp::Find
                    | CollectionOp::Fold => src.upper,
                    CollectionOp::Filter => {
                        if kind == CollectionKind::Seq {
                            src.upper
                        } else {
                            src.upper.min(1)
                        }
                    }
                    CollectionOp::Group => {
                        if kind != CollectionKind::Seq {
                            return Err("group requires Seq".into());
                        }
                        let out = self.ty(result.as_ref().ok_or("group requires result Map")?)?;
                        let (out_kind, out_key, out_value, out_cap) = self.collection_shape(out)?;
                        let Ty::Named(count_id) = out_value.ok_or("group requires count value")? else {
                            unreachable!()
                        };
                        let TypeShape::Range { min, max } = self.program.types[count_id].shape else {
                            unreachable!()
                        };
                        let Ty::Named(key_id) = key else { unreachable!() };
                        let TypeShape::Range {
                            min: key_min,
                            max: key_max,
                        } = self.program.types[key_id].shape
                        else {
                            unreachable!()
                        };
                        let distinct = (key_max as i128 - key_min as i128 + 1).min(usize::MAX as i128) as usize;
                        if out_kind != CollectionKind::Map
                            || out_key != key
                            || out_cap < src.upper.min(distinct)
                            || min > 1
                            || max < src.upper as i64
                        {
                            return Err("group Map capacity/count cannot cover every valid input".into());
                        }
                        return Ok(CollectionBounds {
                            ty: out,
                            upper: src.upper.min(distinct),
                        });
                    }
                    CollectionOp::Join => unreachable!(),
                };
                if matches!(op, CollectionOp::SortAsc | CollectionOp::SortDesc) && kind != CollectionKind::Seq {
                    return Err("sort requires Seq".into());
                }
                Ok(CollectionBounds { ty: src.ty, upper })
            }
            ExprKind::Call { name, args } => {
                let function = &self.program.functions[*self.functions.get(name).ok_or("unknown pure function")?];
                if args.len() != function.params.len() {
                    return Err("wrong pure call argument count".into());
                }
                let mut local = HashMap::new();
                for (arg, param) in args.iter().zip(&function.params) {
                    let expected = self.ty(&param.ty)?;
                    self.unify(self.infer(arg, vars)?, expected)?;
                    local.insert(param.name.clone(), expected);
                }
                let ty = self.ty(&function.result)?;
                let (_, _, _, cap) = self.collection_shape(ty)?;
                Ok(CollectionBounds { ty, upper: cap })
            }
            ExprKind::If { condition, yes, no } => {
                self.unify(self.infer(condition, vars)?, Ty::Bool)?;
                let left = self.collection_bounds(yes, vars)?;
                let right = self.collection_bounds(no, vars)?;
                self.unify(left.ty, right.ty)?;
                Ok(CollectionBounds {
                    ty: left.ty,
                    upper: left.upper.max(right.upper),
                })
            }
            _ => Err("collection requires an owned constructor, parameter, pure call or conditional".into()),
        }
        .map_err(|e: String| format!("line {}: {e}", expr.line))
    }

    fn infer(&self, expr: &Expr, vars: &HashMap<String, Ty>) -> Result<Ty, String> {
        let result = (|| match &expr.kind {
            ExprKind::Int(_) => Ok(Ty::Literal),
            ExprKind::Bool(_) => Ok(Ty::Bool),
            ExprKind::CollectionOp {
                op: CollectionOp::Join, ..
            } => self.collection_bounds(expr, vars).map(|bounds| bounds.ty),
            ExprKind::Collection { .. } | ExprKind::CollectionOp { .. } => {
                let bounds = self.collection_bounds(expr, vars)?;
                let ty = bounds.ty;
                let ExprKind::CollectionOp { op, result, source, .. } = &expr.kind else {
                    return Ok(ty);
                };
                if !matches!(op, CollectionOp::Find | CollectionOp::Fold) {
                    return Ok(ty);
                }
                let target = result
                    .as_ref()
                    .ok_or_else(|| "find/fold require explicit nominal result type".to_owned())?;
                let output = self.ty(target)?;
                let (_, key, value, _) = self.collection_shape(ty)?;
                if *op == CollectionOp::Find {
                    let Ty::Named(i) = output else {
                        return Err("find requires Option result".into());
                    };
                    let TypeShape::Option(payload) = &self.program.types[i].shape else {
                        return Err("find requires a declared Option result".into());
                    };
                    if self.ty(payload)? != value.unwrap_or(key) {
                        return Err("find Option payload must match the collection element/value type".into());
                    }
                } else {
                    let Ty::Named(i) = output else {
                        return Err("fold requires nominal Int result".into());
                    };
                    let TypeShape::Range { min, max } = self.program.types[i].shape else {
                        return Err("fold requires a nominal Int result".into());
                    };
                    if let Ok((_, elements)) = self.collection_const(source) {
                        let mut sum = 0i64;
                        for item in &elements {
                            sum = sum
                                .checked_add(item.1.unwrap_or(item.0))
                                .ok_or("collection fold intermediate overflows i64")?;
                        }
                        if sum < min || sum > max {
                            return Err("collection fold result outside nominal range".into());
                        }
                    }
                }
                Ok(output)
            }
            ExprKind::Decimal {
                ty,
                negative,
                integral,
                fractional,
            } => {
                let t = self.ty(ty)?;
                let Ty::Named(i) = t else { unreachable!() };
                let TypeShape::Decimal { scale, .. } = self.program.types[i].shape else {
                    return Err(format!("{ty} is not a decimal type"));
                };
                decimal_raw(*negative, *integral, fractional, scale)?;
                Ok(t)
            }
            ExprKind::BigInt { ty, decimal } => {
                let t = self.ty(ty)?;
                let Ty::Named(i) = t else { unreachable!() };
                let TypeShape::BigInt { bits } = self.program.types[i].shape else {
                    return Err(format!("{ty} is not a big integer type"));
                };
                bigint_limbs(bits, decimal)?;
                Ok(t)
            }
            ExprKind::Rescale { ty, value } => {
                let target = self.ty(ty)?;
                let source = self.infer(value, vars)?;
                let (Ty::Named(a), Ty::Named(b)) = (source, target) else {
                    return Err("rescale requires two decimal types".to_owned());
                };
                if !matches!(self.program.types[a].shape, TypeShape::Decimal { .. })
                    || !matches!(self.program.types[b].shape, TypeShape::Decimal { .. })
                {
                    return Err("rescale requires two decimal types".to_owned());
                }
                Ok(target)
            }
            ExprKind::Round { ty, value } => {
                let target = self.ty(ty)?;
                let source = self.infer(value, vars)?;
                let (Ty::Named(a), Ty::Named(b)) = (source, target) else {
                    return Err("round requires two decimal types".to_owned());
                };
                let (TypeShape::Decimal { scale: from, .. }, TypeShape::Decimal { scale: to, .. }) =
                    (&self.program.types[a].shape, &self.program.types[b].shape)
                else {
                    return Err("round requires two decimal types".to_owned());
                };
                if from <= to {
                    return Err("round requires a strictly coarser target scale".to_owned());
                }
                Ok(target)
            }
            ExprKind::Multiply { ty, left, right } | ExprKind::Divide { ty, left, right } => {
                let target = self.ty(ty)?;
                let a = self.infer(left, vars)?;
                let b = self.infer(right, vars)?;
                for t in [target, a, b] {
                    if !matches!(t, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::Decimal { .. })) {
                        return Err("multiply/divide requires three nominal decimal types".to_owned());
                    }
                }
                Ok(target)
            }
            ExprKind::Text { ty, value } => {
                let t = self.ty(ty)?;
                let Ty::Named(i) = t else { unreachable!() };
                let TypeShape::Text { max_bytes } = self.program.types[i].shape else {
                    return Err(format!("{ty} is not a Unicode text type"));
                };
                if value.len() > max_bytes {
                    return Err(format!("text literal exceeds {ty} byte bound"));
                }
                Ok(t)
            }
            ExprKind::Bytes { ty, value } => {
                let t = self.ty(ty)?;
                let Ty::Named(i) = t else { unreachable!() };
                let TypeShape::Bytes { max_bytes } = self.program.types[i].shape else {
                    return Err(format!("{ty} is not a byte sequence type"));
                };
                if value.len() > max_bytes {
                    return Err(format!("byte literal exceeds {ty} byte bound"));
                }
                Ok(t)
            }
            ExprKind::Length { ty, value } => {
                let target = self.ty(ty)?;
                if !self.integer_numeric(target) || target == Ty::Literal {
                    return Err("length target requires nominal Int range".to_owned());
                }
                let input = self.infer(value, vars)?;
                if !matches!(input, Ty::Named(i) if matches!(self.program.types[i].shape,
                        TypeShape::Text { .. } | TypeShape::Bytes { .. }))
                {
                    return Err("length requires Text or Bytes".to_owned());
                }
                Ok(target)
            }
            ExprKind::Var(name) => vars
                .get(name)
                .copied()
                .ok_or_else(|| format!("unknown variable/member {name}; pure functions cannot access row")),
            ExprKind::Variant { ty, case, payload } => {
                let t = self.ty(ty)?;
                let (_, expected) = self.variant(t, case)?;
                match (expected, payload) {
                    (None, None) => (),
                    (Some(expected), Some(value)) => {
                        self.unify(self.infer(value, vars)?, expected)?;
                    }
                    (None, Some(_)) => return Err(format!("{ty}.{case} forbids a payload")),
                    (Some(_), None) => return Err(format!("{ty}.{case} requires one payload")),
                }
                Ok(t)
            }
            ExprKind::Record { ty, fields } => {
                let t = self.ty(ty)?;
                let Ty::Named(i) = t else { unreachable!() };
                let TypeShape::Record { fields: declared, .. } = &self.program.types[i].shape else {
                    return Err(format!("{ty} is not a record type"));
                };
                if fields.len() != declared.len() {
                    return Err(format!("{ty} record field count mismatch"));
                }
                let mut seen = HashSet::new();
                for (name, value) in fields {
                    if !seen.insert(name) {
                        return Err(format!("duplicate record field {name}"));
                    }
                    let field = declared
                        .iter()
                        .find(|f| f.name == *name)
                        .ok_or_else(|| format!("unknown record field {ty}.{name}"))?;
                    self.unify(self.infer(value, vars)?, self.ty(&field.ty)?)?;
                }
                Ok(t)
            }
            ExprKind::Member { value, field } => {
                if let ExprKind::Var(name) = &value.kind {
                    if !vars.contains_key(name) && self.types.contains_key(name) {
                        let t = self.ty(name)?;
                        let (_, payload) = self.variant(t, field)?;
                        if payload.is_some() {
                            return Err(format!("{name}.{field} requires one payload"));
                        }
                        return Ok(t);
                    }
                }
                let t = self.infer(value, vars)?;
                self.record_field(t, field).map(|(_, field_ty)| field_ty)
            }
            ExprKind::Convert { ty, value, narrowing } => {
                let from = self.infer(value, vars)?;
                let to = self.ty(ty)?;
                if !self.integer_numeric(from) || !self.integer_numeric(to) || from == to {
                    return Err("conversion requires distinct nominal integer ranges".to_owned());
                }
                if !narrowing && from != Ty::Literal {
                    let (Ty::Named(a), Ty::Named(b)) = (from, to) else {
                        unreachable!()
                    };
                    let TypeShape::Range {
                        min: source_min,
                        max: source_max,
                    } = &self.program.types[a].shape
                    else {
                        unreachable!()
                    };
                    let TypeShape::Range {
                        min: target_min,
                        max: target_max,
                    } = &self.program.types[b].shape
                    else {
                        unreachable!()
                    };
                    if source_min < target_min || source_max > target_max {
                        return Err(
                            "unsafe conversion may lose range; use checked narrow in a proven context".to_owned(),
                        );
                    }
                }
                Ok(to)
            }
            ExprKind::Unary { op, expr } => {
                let t = self.infer(expr, vars)?;
                match op {
                    UnaryOp::Neg if self.numeric(t) => Ok(t),
                    UnaryOp::Not if t == Ty::Bool => Ok(t),
                    _ => Err("invalid operand type for unary operator".to_owned()),
                }
            }
            ExprKind::Binary { op, left, right } => {
                let l = self.infer(left, vars)?;
                let r = self.infer(right, vars)?;
                let t = self.binary_type(*op, l, r, left, right)?;
                match op {
                        BinaryOp::And | BinaryOp::Or if t == Ty::Bool => Ok(Ty::Bool),
                        BinaryOp::Eq | BinaryOp::Ne if !self.sum(t) => Ok(Ty::Bool),
                        BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge if self.numeric(t) => Ok(Ty::Bool),
                        BinaryOp::Add | BinaryOp::Sub if self.numeric(t) => Ok(t),
                        BinaryOp::Mul if self.numeric(t) && (signed_constant(left) || signed_constant(right)) => Ok(t),
                        _ => Err("operator requires numeric operands of the same nominal type; multiplication requires a syntactic signed constant".to_owned()),
                    }
            }
            ExprKind::Call { name, args } => {
                let index = *self
                    .functions
                    .get(name)
                    .ok_or_else(|| format!("unknown pure function {name}; effects are closed"))?;
                let function = &self.program.functions[index];
                if args.len() != function.params.len() {
                    return Err(format!("wrong argument count for {name}"));
                }
                for (arg, param) in args.iter().zip(&function.params) {
                    self.unify(self.infer(arg, vars)?, self.ty(&param.ty)?)?;
                }
                self.ty(&function.result)
            }
            ExprKind::If { condition, yes, no } => {
                self.unify(self.infer(condition, vars)?, Ty::Bool)?;
                self.unify(self.infer(yes, vars)?, self.infer(no, vars)?)
            }
            ExprKind::Match { value, arms } => {
                let t = self.infer(value, vars)?;
                let count = match t {
                    Ty::Named(i) => match &self.program.types[i].shape {
                        TypeShape::Enum(cases) => cases.len(),
                        TypeShape::Option(_) => 2,
                        TypeShape::Result { .. } => 2,
                        TypeShape::Variant(cases) => cases.len(),
                        _ => return Err("match requires an enum or sum".to_owned()),
                    },
                    _ => return Err("match requires an enum or sum".to_owned()),
                };
                let mut seen = HashSet::new();
                let mut result = None;
                for arm in arms {
                    if self.ty(&arm.ty)? != t {
                        return Err(format!(
                            "line {}: match arm belongs to a different enum or sum",
                            arm.line
                        ));
                    }
                    let (variant, payload) = self.variant(t, &arm.case)?;
                    if !seen.insert(variant) {
                        return Err(format!(
                            "line {}: duplicate match arm {}.{}",
                            arm.line, arm.ty, arm.case
                        ));
                    }
                    let mut local = vars.clone();
                    match (payload, &arm.binding) {
                        (Some(ty), Some(name)) => {
                            identifier(name).map_err(|e| format!("line {}: {e}", arm.line))?;
                            if name == "_" {
                                return Err(format!("line {}: wildcard binding is not supported", arm.line));
                            }
                            local.insert(name.clone(), ty);
                        }
                        (None, None) => (),
                        (Some(_), None) => return Err(format!("line {}: payload case requires a binding", arm.line)),
                        (None, Some(_)) => {
                            return Err(format!("line {}: payload-free case forbids a binding", arm.line))
                        }
                    }
                    let arm_type = self.infer(&arm.value, &local)?;
                    result = Some(match result {
                        None => arm_type,
                        Some(previous) => self.unify(previous, arm_type)?,
                    });
                }
                if seen.len() != count {
                    return Err("nonexhaustive enum or sum match".to_owned());
                }
                result.ok_or_else(|| "empty match".to_owned())
            }
        })();
        result.map_err(|e| format!("line {}: {e}", expr.line))
    }

    fn variant(&self, ty: Ty, case: &str) -> Result<(usize, Option<Ty>), String> {
        if let Ty::Named(i) = ty {
            match &self.program.types[i].shape {
                TypeShape::Enum(cases) => {
                    return cases
                        .iter()
                        .position(|s| s == case)
                        .map(|index| (index, None))
                        .ok_or_else(|| format!("unknown enum case {case}"));
                }
                TypeShape::Option(payload) => {
                    return match case {
                        "None" => Ok((0, None)),
                        "Some" => Ok((1, Some(self.ty(payload)?))),
                        _ => Err(format!("unknown Option case {case}")),
                    }
                }
                TypeShape::Result { ok, err } => {
                    return match case {
                        "Ok" => Ok((0, Some(self.ty(ok)?))),
                        "Err" => Ok((1, Some(self.ty(err)?))),
                        _ => Err(format!("unknown Result case {case}")),
                    }
                }
                TypeShape::Variant(cases) => {
                    return cases
                        .iter()
                        .enumerate()
                        .find(|(_, c)| c.name == case)
                        .map(|(index, c)| Ok((index, c.payload.as_ref().map(|ty| self.ty(ty)).transpose()?)))
                        .unwrap_or_else(|| Err(format!("unknown variant case {case}")))
                }
                TypeShape::Range { .. }
                | TypeShape::BigInt { .. }
                | TypeShape::Decimal { .. }
                | TypeShape::Text { .. }
                | TypeShape::Bytes { .. }
                | TypeShape::Record { .. }
                | TypeShape::Collection { .. }
                | TypeShape::Secret { .. } => (),
            }
        }
        Err("variant requires an enum or sum type".to_owned())
    }

    fn scalar_bound(&self, ty: Ty, value: &str) -> String {
        let interval = |lo, hi, upper: &str| {
            if self.solver.evidence.is_none() {
                return format!("(and (<= {} {value}) ({upper} {value} {}))", numeral(lo), numeral(hi));
            }
            let lower = self.solver.app("<=", &self.solver.number(lo), Some(value));
            let upper = self.solver.app(upper, value, Some(&self.solver.number(hi)));
            self.solver.app("and", &lower, Some(&upper))
        };
        match ty {
            Ty::Bool => "true".to_owned(),
            Ty::Literal => interval(i64::MIN, i64::MAX, "<="),
            Ty::Named(i) => match &self.program.types[i].shape {
                TypeShape::Range { min, max } | TypeShape::Decimal { min, max, .. } => interval(*min, *max, "<="),
                TypeShape::BigInt { bits } => {
                    let max = bigint_max(*bits);
                    format!("(and (<= (- {max}) {value}) (<= {value} {max}))")
                }
                TypeShape::Enum(cases) => interval(0, cases.len() as i64, "<"),
                TypeShape::Text { max_bytes } | TypeShape::Bytes { max_bytes } => {
                    format!("(and (<= 0 (str.len {value})) (<= (str.len {value}) {max_bytes}))")
                }
                _ => unreachable!("compound bounds require structured value"),
            },
        }
    }

    fn cases(&self, i: usize) -> Result<Vec<Option<&str>>, String> {
        match &self.program.types[i].shape {
            TypeShape::Option(payload) => Ok(vec![None, Some(payload)]),
            TypeShape::Result { ok, err } => Ok(vec![Some(ok), Some(err)]),
            TypeShape::Variant(cases) => Ok(cases.iter().map(|case| case.payload.as_deref()).collect()),
            _ => Err("expected sum declaration".to_owned()),
        }
    }

    fn bound(&self, ty: Ty, value: &Value) -> String {
        match value {
            Value::Scalar { term, .. } => self.scalar_bound(ty, term),
            Value::Sum { tag, payloads, .. } => {
                let Ty::Named(i) = ty else {
                    unreachable!("sum type checked before proof")
                };
                let cases = self.cases(i).expect("checked sum declaration");
                let clauses = cases
                    .iter()
                    .enumerate()
                    .map(|(index, payload_ty)| {
                        let condition = match (payload_ty, &payloads[index]) {
                            (Some(name), Some(payload)) => self.bound(self.ty(name).unwrap(), payload),
                            (None, None) => "true".to_owned(),
                            _ => "false".to_owned(),
                        };
                        format!("(and (= {tag} {index}) {condition})")
                    })
                    .collect::<Vec<_>>();
                format!("(or {})", clauses.join(" "))
            }
            Value::Record { fields, .. } => {
                let Ty::Named(i) = ty else {
                    unreachable!("record requires named type")
                };
                let TypeShape::Record { fields: declared, .. } = &self.program.types[i].shape else {
                    unreachable!("record bound")
                };
                let clauses = fields
                    .iter()
                    .zip(declared)
                    .map(|(field, decl)| self.bound(self.ty(&decl.ty).unwrap(), field))
                    .collect::<Vec<_>>();
                format!("(and {})", clauses.join(" "))
            }
            Value::Collection { ty: actual, .. } | Value::Joined { ty: actual, .. } => {
                assert_eq!(*actual, ty, "collection result nominal match");
                "true".to_owned()
            }
            Value::SymbolicCollection {
                slots,
                length,
                ty: actual,
            } => {
                assert_eq!(*actual, ty, "symbolic collection nominal match");
                let (kind, key, payload, cap) = self.collection_shape(ty).expect("validated collection");
                let mut clauses = vec![
                    format!(
                        "(and (<= 0 {}) (<= {} {cap}))",
                        length.as_deref().unwrap_or("0"),
                        length.as_deref().unwrap_or("0")
                    ),
                    format!(
                        "(<= (+ 0 {}) {cap})",
                        slots
                            .iter()
                            .map(|slot| format!("(ite {} 1 0)", slot.active))
                            .collect::<Vec<_>>()
                            .join(" ")
                    ),
                ];
                for (index, slot) in slots.iter().enumerate() {
                    clauses.push(format!("(=> {} {})", slot.active, self.scalar_bound(key, &slot.key)));
                    if let (Some(payload_ty), Some(value)) = (payload, &slot.value) {
                        clauses.push(format!("(=> {} {})", slot.active, self.scalar_bound(payload_ty, value)));
                    }
                    if kind != CollectionKind::Seq && index > 0 {
                        let previous = &slots[index - 1];
                        clauses.push(format!(
                            "(=> (and {} {}) (< {} {}))",
                            previous.active, slot.active, previous.key, slot.key
                        ));
                    }
                }
                format!("(and {})", clauses.join(" "))
            }
            Value::BoundedOutput { ty: actual } => {
                assert_eq!(*actual, ty, "bounded output nominal match");
                "true".to_owned()
            }
            Value::BoundedCollection(bounds) => {
                assert_eq!(bounds.ty, ty, "collection parameter/result nominal match");
                "true".to_owned()
            }
        }
    }

    fn choose(&self, condition: &str, yes: Value, no: Value) -> Result<Value, String> {
        let ty = self.unify(yes.ty(), no.ty())?;
        match (yes, no) {
            (Value::Scalar { term: y, .. }, Value::Scalar { term: n, .. }) => Ok(Value::Scalar {
                term: self.solver.ite(condition, &y, &n, ty),
                ty,
            }),
            (
                Value::Sum {
                    tag: yt, payloads: yp, ..
                },
                Value::Sum {
                    tag: nt, payloads: np, ..
                },
            ) => {
                let payloads = yp
                    .into_iter()
                    .zip(np)
                    .map(|(left, right)| match (left, right) {
                        (Some(left), Some(right)) => self.choose(condition, left, right).map(Some),
                        (Some(value), None) | (None, Some(value)) => Ok(Some(value)),
                        (None, None) => Ok(None),
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                Ok(Value::Sum {
                    tag: format!("(ite {condition} {yt} {nt})"),
                    payloads,
                    ty,
                })
            }
            (Value::Record { fields: yf, .. }, Value::Record { fields: nf, .. }) if yf.len() == nf.len() => {
                let fields = yf
                    .into_iter()
                    .zip(nf)
                    .map(|(y, n)| self.choose(condition, y, n))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Value::Record { fields, ty })
            }
            (Value::SymbolicCollection { slots: ys, .. }, Value::SymbolicCollection { slots: ns, .. })
                if ys.len().max(ns.len()) <= CONTENT_PROOF_SLOTS =>
            {
                let mut slots = Vec::with_capacity(ys.len().max(ns.len()));
                for index in 0..ys.len().max(ns.len()) {
                    let y = ys.get(index);
                    let n = ns.get(index);
                    let active = format!(
                        "(ite {condition} {} {})",
                        y.map_or("false", |s| s.active.as_str()),
                        n.map_or("false", |s| s.active.as_str())
                    );
                    let key = format!(
                        "(ite {condition} {} {})",
                        y.map_or("0", |s| s.key.as_str()),
                        n.map_or("0", |s| s.key.as_str())
                    );
                    let value =
                        if y.and_then(|s| s.value.as_ref()).is_some() || n.and_then(|s| s.value.as_ref()).is_some() {
                            Some(format!(
                                "(ite {condition} {} {})",
                                y.and_then(|s| s.value.as_deref()).unwrap_or("0"),
                                n.and_then(|s| s.value.as_deref()).unwrap_or("0")
                            ))
                        } else {
                            None
                        };
                    slots.push(CollectionSlot { active, key, value });
                }
                Ok(Value::SymbolicCollection {
                    slots,
                    length: None,
                    ty,
                })
            }
            (Value::Collection { elements, .. }, Value::SymbolicCollection { slots, .. }) => self.choose(
                condition,
                Value::SymbolicCollection {
                    slots: elements
                        .into_iter()
                        .map(|(key, value)| CollectionSlot {
                            active: "true".to_owned(),
                            key: numeral(key),
                            value: value.map(numeral),
                        })
                        .collect(),
                    length: None,
                    ty,
                },
                Value::SymbolicCollection {
                    slots,
                    length: None,
                    ty,
                },
            ),
            (Value::SymbolicCollection { slots, .. }, Value::Collection { elements, .. }) => self.choose(
                condition,
                Value::SymbolicCollection {
                    slots,
                    length: None,
                    ty,
                },
                Value::SymbolicCollection {
                    slots: elements
                        .into_iter()
                        .map(|(key, value)| CollectionSlot {
                            active: "true".to_owned(),
                            key: numeral(key),
                            value: value.map(numeral),
                        })
                        .collect(),
                    length: None,
                    ty,
                },
            ),
            (Value::BoundedCollection(a), Value::BoundedCollection(b)) => {
                Ok(Value::BoundedCollection(CollectionBounds {
                    ty,
                    upper: a.upper.max(b.upper),
                }))
            }
            (Value::BoundedCollection(a), Value::Collection { elements, .. })
            | (Value::Collection { elements, .. }, Value::BoundedCollection(a)) => {
                Ok(Value::BoundedCollection(CollectionBounds {
                    ty,
                    upper: a.upper.max(elements.len()),
                }))
            }
            (Value::Collection { elements: a, .. }, Value::Collection { elements: b, .. })
                if a.len().max(b.len()) <= CONTENT_PROOF_SLOTS =>
            {
                self.choose(
                    condition,
                    Value::SymbolicCollection {
                        slots: a
                            .into_iter()
                            .map(|(key, value)| CollectionSlot {
                                active: "true".to_owned(),
                                key: numeral(key),
                                value: value.map(numeral),
                            })
                            .collect(),
                        length: None,
                        ty,
                    },
                    Value::SymbolicCollection {
                        slots: b
                            .into_iter()
                            .map(|(key, value)| CollectionSlot {
                                active: "true".to_owned(),
                                key: numeral(key),
                                value: value.map(numeral),
                            })
                            .collect(),
                        length: None,
                        ty,
                    },
                )
            }
            (Value::Collection { elements: a, .. }, Value::Collection { elements: b, .. }) => {
                Ok(Value::BoundedCollection(CollectionBounds {
                    ty,
                    upper: a.len().max(b.len()),
                }))
            }
            (Value::BoundedCollection(a), Value::SymbolicCollection { slots, .. })
            | (Value::SymbolicCollection { slots, .. }, Value::BoundedCollection(a)) => {
                Ok(Value::BoundedCollection(CollectionBounds {
                    ty,
                    upper: a.upper.max(slots.len()),
                }))
            }
            (Value::BoundedCollection(a), Value::Joined { rows, .. })
            | (Value::Joined { rows, .. }, Value::BoundedCollection(a)) => {
                Ok(Value::BoundedCollection(CollectionBounds {
                    ty,
                    upper: a.upper.max(rows.len()),
                }))
            }
            (Value::Joined { rows: a, .. }, Value::Joined { rows: b, .. }) => {
                Ok(Value::BoundedCollection(CollectionBounds {
                    ty,
                    upper: a.len().max(b.len()),
                }))
            }
            (Value::BoundedOutput { .. }, Value::BoundedOutput { .. }) => Ok(Value::BoundedOutput { ty }),
            _ => Err("scalar/sum branch mismatch".to_owned()),
        }
    }

    fn equality(&self, left: &Value, right: &Value) -> Result<String, String> {
        match (left, right) {
            (Value::Scalar { term: l, .. }, Value::Scalar { term: r, .. }) => Ok(self.solver.app("=", l, Some(r))),
            (
                Value::Sum {
                    tag: lt, payloads: lp, ..
                },
                Value::Sum {
                    tag: rt, payloads: rp, ..
                },
            ) => {
                let mut clauses = vec![format!("(= {lt} {rt})")];
                for (index, (left, right)) in lp.iter().zip(rp).enumerate() {
                    if let (Some(left), Some(right)) = (left, right) {
                        clauses.push(format!("(=> (= {lt} {index}) {})", self.equality(left, right)?));
                    }
                }
                Ok(format!("(and {})", clauses.join(" ")))
            }
            (Value::Record { fields: l, .. }, Value::Record { fields: r, .. }) if l.len() == r.len() => {
                let terms = l
                    .iter()
                    .zip(r)
                    .map(|(a, b)| self.equality(a, b))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(format!("(and {})", terms.join(" ")))
            }
            _ => Err("nominal equality requires compatible scalar or record values".to_owned()),
        }
    }

    fn symbolic(&self, ty: Ty, symbol: &str, declarations: &mut Vec<(String, Ty)>) -> Result<Value, String> {
        if self.sum(ty) {
            let tag = format!("{symbol}_tag");
            declarations.push((tag.clone(), Ty::Literal));
            let Ty::Named(i) = ty else { unreachable!() };
            let payloads = self
                .cases(i)?
                .into_iter()
                .enumerate()
                .map(|(case, payload)| {
                    payload
                        .map(|name| self.symbolic(self.ty(name)?, &format!("{symbol}_case_{case}"), declarations))
                        .transpose()
                })
                .collect::<Result<Vec<_>, String>>()?;
            return Ok(Value::Sum { tag, payloads, ty });
        }
        if let Ty::Named(i) = ty {
            if let TypeShape::Record { fields, .. } = &self.program.types[i].shape {
                let values = fields
                    .iter()
                    .enumerate()
                    .map(|(j, field)| self.symbolic(self.ty(&field.ty)?, &format!("{symbol}_{j}"), declarations))
                    .collect::<Result<Vec<_>, String>>()?;
                return Ok(Value::Record { fields: values, ty });
            }
            if let TypeShape::Collection {
                capacity, key, value, ..
            } = &self.program.types[i].shape
            {
                if *capacity > CONTENT_PROOF_SLOTS
                    || !matches!(self.ty(key)?, Ty::Named(k)
                        if matches!(self.program.types[k].shape, TypeShape::Range { .. }))
                {
                    return Ok(Value::BoundedCollection(CollectionBounds { ty, upper: *capacity }));
                }
                let length = format!("{symbol}_length");
                declarations.push((length.clone(), Ty::Literal));
                let mut slots = Vec::with_capacity(*capacity);
                for index in 0..*capacity {
                    let key = format!("{symbol}_key_{index}");
                    declarations.push((key.clone(), Ty::Literal));
                    let payload = value.as_ref().map(|_| format!("{symbol}_value_{index}"));
                    if let Some(name) = &payload {
                        declarations.push((name.clone(), Ty::Literal));
                    }
                    slots.push(CollectionSlot {
                        active: format!("(< {index} {length})"),
                        key,
                        value: payload,
                    });
                }
                // Native Set/Map storage is ascending by key. Its bound below
                // enforces strict order for active positions (thus uniqueness).
                return Ok(Value::SymbolicCollection {
                    slots,
                    length: Some(length),
                    ty,
                });
            }
        }
        declarations.push((symbol.to_owned(), ty));
        if let Some(export) = &self.solver.evidence {
            export.variable(symbol, ty);
        }
        Ok(Value::Scalar {
            term: symbol.to_owned(),
            ty,
        })
    }

    fn prove(
        &mut self,
        label: &str,
        declarations: &[(String, Ty)],
        assumptions: &[String],
        claim: String,
    ) -> Result<(), String> {
        self.solver.query(label, declarations, assumptions, Some(&claim))
    }

    fn record_rules(
        &mut self,
        value: &Value,
        declarations: &[(String, Ty)],
        assumptions: &[String],
        obligations: bool,
    ) -> Result<Vec<(String, String)>, String> {
        let Ty::Named(i) = value.ty() else {
            return Ok(Vec::new());
        };
        let program = self.program;
        if let Value::Sum { tag, payloads, .. } = value {
            let mut terms = Vec::new();
            for (index, payload) in payloads.iter().enumerate() {
                if let Some(payload) = payload {
                    let mut context = assumptions.to_vec();
                    context.push(format!("(= {tag} {index})"));
                    for (name, term) in self.record_rules(payload, declarations, &context, obligations)? {
                        terms.push((name, format!("(=> (= {tag} {index}) {term})")));
                    }
                }
            }
            return Ok(terms);
        }
        let TypeShape::Record { fields, invariants } = &program.types[i].shape else {
            return Ok(Vec::new());
        };
        let mut terms = Vec::new();
        if let Value::Record { fields: values, .. } = value {
            for (nested, _) in values.iter().zip(fields) {
                terms.extend(self.record_rules(nested, declarations, assumptions, obligations)?);
            }
        }
        let local = HashMap::from([("value".to_owned(), value.clone())]);
        for invariant in invariants {
            let result = self.eval(&invariant.expr, &local, declarations, assumptions, obligations)?;
            terms.push((invariant.name.clone(), result.scalar()?.to_owned()));
        }
        Ok(terms)
    }

    fn record_rule_safe(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Call { .. }
            | ExprKind::Record { .. }
            | ExprKind::Collection { .. }
            | ExprKind::CollectionOp { .. } => false,
            ExprKind::Member { value, .. }
            | ExprKind::Convert { value, .. }
            | ExprKind::Rescale { value, .. }
            | ExprKind::Round { value, .. }
            | ExprKind::Unary { expr: value, .. } => Self::record_rule_safe(value),
            ExprKind::Binary { left, right, .. } => Self::record_rule_safe(left) && Self::record_rule_safe(right),
            ExprKind::Multiply { left, right, .. } | ExprKind::Divide { left, right, .. } => {
                Self::record_rule_safe(left) && Self::record_rule_safe(right)
            }
            ExprKind::If { condition, yes, no } => {
                Self::record_rule_safe(condition) && Self::record_rule_safe(yes) && Self::record_rule_safe(no)
            }
            ExprKind::Match { value, arms } => {
                Self::record_rule_safe(value) && arms.iter().all(|a| Self::record_rule_safe(&a.value))
            }
            ExprKind::Variant {
                payload: Some(value), ..
            } => Self::record_rule_safe(value),
            _ => true,
        }
    }

    fn ordered_slots(slots: &mut [CollectionSlot], descending: bool) {
        if slots.is_empty() {
            return;
        }
        // Rank each occupied entry by key and original index for ties. Unlike
        // textual compare-swap expansion, expressions have polynomial size.
        // Tied Seq values are equal; Set/Map keys were proved unique.
        let original = slots.to_vec();
        let count = format!(
            "(+ 0 {})",
            original
                .iter()
                .map(|slot| format!("(ite {} 1 0)", slot.active))
                .collect::<Vec<_>>()
                .join(" ")
        );
        let ranks = original
            .iter()
            .enumerate()
            .map(|(index, slot)| {
                let mut earlier = Vec::with_capacity(original.len().saturating_sub(1));
                for (other_index, other) in original.iter().enumerate() {
                    if other_index == index {
                        continue;
                    }
                    let cmp = if descending { ">" } else { "<" };
                    earlier.push(format!(
                        "(ite (and {} (or ({} {} {}) (and (= {} {}) {}))) 1 0)",
                        other.active,
                        cmp,
                        other.key,
                        slot.key,
                        other.key,
                        slot.key,
                        other_index < index
                    ));
                }
                format!("(+ 0 {})", earlier.join(" "))
            })
            .collect::<Vec<_>>();
        for (index, output) in slots.iter_mut().enumerate() {
            let mut key = "0".to_owned();
            let mut value = original[0].value.as_ref().map(|_| "0".to_owned());
            for (slot, rank) in original.iter().zip(&ranks).rev() {
                let selected = format!("(and {} (= {rank} {index}))", slot.active);
                key = format!("(ite {selected} {} {key})", slot.key);
                if let (Some(current), Some(payload)) = (&mut value, &slot.value) {
                    *current = format!("(ite {selected} {payload} {current})");
                }
            }
            *output = CollectionSlot {
                active: format!("(< {index} {count})"),
                key,
                value,
            };
        }
    }

    fn content_collection(
        &mut self,
        expr: &Expr,
        vars: &HashMap<String, Value>,
        declarations: &[(String, Ty)],
        assumptions: &[String],
        obligations: bool,
    ) -> Result<Value, String> {
        let types = vars.iter().map(|(name, value)| (name.clone(), value.ty())).collect();
        let bounds = self.collection_bounds(expr, &types)?;
        let (kind, key_ty, value_ty, _) = self.collection_shape(bounds.ty)?;
        match &expr.kind {
            ExprKind::Collection { items, .. } => {
                if items.len() > CONTENT_PROOF_SLOTS {
                    return self.eval_bounded_collection(expr, vars, declarations, assumptions, obligations);
                }
                let mut slots = Vec::with_capacity(items.len());
                for (key, payload) in items {
                    let key_value = self.eval(key, vars, declarations, assumptions, obligations)?;
                    if obligations {
                        self.prove(
                            &format!("line {}: nominal collection element/key", key.line),
                            declarations,
                            assumptions,
                            self.bound(key_ty, &key_value),
                        )?;
                    }
                    let value = if let Some(payload) = payload {
                        let value = self.eval(payload, vars, declarations, assumptions, obligations)?;
                        if obligations {
                            self.prove(
                                &format!("line {}: nominal Map payload", payload.line),
                                declarations,
                                assumptions,
                                self.bound(value_ty.ok_or("missing Map payload")?, &value),
                            )?;
                        }
                        Some(value.scalar()?.to_owned())
                    } else {
                        None
                    };
                    slots.push(CollectionSlot {
                        active: "true".to_owned(),
                        key: key_value.scalar()?.to_owned(),
                        value,
                    });
                }
                if kind != CollectionKind::Seq {
                    if obligations && slots.len() > 1 {
                        self.prove(
                            &format!("line {}: unique Set items or Map keys", expr.line),
                            declarations,
                            assumptions,
                            format!(
                                "(distinct {})",
                                slots.iter().map(|slot| slot.key.as_str()).collect::<Vec<_>>().join(" ")
                            ),
                        )?;
                    }
                    if slots.len() > 8 {
                        return Ok(Value::BoundedCollection(bounds));
                    }
                    Self::ordered_slots(&mut slots, false);
                }
                Ok(Value::SymbolicCollection {
                    slots,
                    length: None,
                    ty: bounds.ty,
                })
            }
            ExprKind::CollectionOp {
                op,
                result,
                source,
                other,
                args,
            } => {
                let source_value = self.eval(source, vars, declarations, assumptions, obligations)?;
                if let Some(other) = other {
                    self.eval(other, vars, declarations, assumptions, obligations)?;
                }
                let mut operands = Vec::with_capacity(args.len());
                for (index, arg) in args.iter().enumerate() {
                    let value = self.eval(arg, vars, declarations, assumptions, obligations)?;
                    if obligations {
                        self.prove(
                            &format!("line {}: nominal collection operand", arg.line),
                            declarations,
                            assumptions,
                            self.bound(
                                if index == 1 {
                                    value_ty.ok_or("missing Map payload")?
                                } else {
                                    key_ty
                                },
                                &value,
                            ),
                        )?;
                    }
                    operands.push(value.scalar()?.to_owned());
                }
                let source_ty = source_value.ty();
                let mut slots = match source_value {
                    Value::SymbolicCollection { slots, .. } => slots,
                    Value::Collection { elements, .. } => elements
                        .into_iter()
                        .map(|(key, value)| CollectionSlot {
                            active: "true".to_owned(),
                            key: numeral(key),
                            value: value.map(numeral),
                        })
                        .collect(),
                    _ if matches!(op, CollectionOp::Find | CollectionOp::Fold) => {
                        let output = self.ty(result.as_ref().ok_or("find/fold requires result type")?)?;
                        if *op == CollectionOp::Fold {
                            let (_, key, payload, _) = self.collection_shape(source_ty)?;
                            let Ty::Named(item) = payload.unwrap_or(key) else {
                                unreachable!()
                            };
                            let TypeShape::Range {
                                min: item_min,
                                max: item_max,
                            } = self.program.types[item].shape
                            else {
                                unreachable!()
                            };
                            let Ty::Named(result_id) = output else { unreachable!() };
                            let TypeShape::Range { min, max } = self.program.types[result_id].shape else {
                                unreachable!()
                            };
                            let upper = self.collection_bounds(source, &types)?.upper as i128;
                            let low = 0i128.min(item_min as i128 * upper);
                            let high = 0i128.max(item_max as i128 * upper);
                            if low < min as i128 || high > max as i128 {
                                return Err(format!(
                                    "line {}: collection fold intermediate or result may overflow nominal i64 range",
                                    expr.line
                                ));
                            }
                        }
                        return Ok(Value::BoundedOutput { ty: output });
                    }
                    _ => return Ok(Value::BoundedCollection(bounds)),
                };
                match op {
                    CollectionOp::Find => {
                        let ty = self.ty(result.as_ref().ok_or("find requires result type")?)?;
                        let payload_ty = value_ty.unwrap_or(key_ty);
                        let mut tag = "0".to_owned();
                        let mut payload = "0".to_owned();
                        for slot in slots.iter().rev() {
                            let hit = format!("(and {} (= {} {}))", slot.active, slot.key, operands[0]);
                            tag = format!("(ite {hit} 1 {tag})");
                            payload = format!("(ite {hit} {} {payload})", slot.value.as_deref().unwrap_or(&slot.key));
                        }
                        Ok(Value::Sum {
                            tag,
                            payloads: vec![
                                None,
                                Some(Value::Scalar {
                                    term: payload,
                                    ty: payload_ty,
                                }),
                            ],
                            ty,
                        })
                    }
                    CollectionOp::Fold => {
                        let ty = self.ty(result.as_ref().ok_or("fold requires result type")?)?;
                        let mut total = "0".to_owned();
                        for slot in &slots {
                            let next = format!(
                                "(+ {total} (ite {} {} 0))",
                                slot.active,
                                slot.value.as_deref().unwrap_or(&slot.key)
                            );
                            if obligations {
                                self.prove(
                                    &format!(
                                        "line {}: collection fold intermediate nominal and native i64 range",
                                        expr.line
                                    ),
                                    declarations,
                                    assumptions,
                                    self.scalar_bound(ty, &next),
                                )?;
                            }
                            total = next;
                        }
                        Ok(Value::Scalar { term: total, ty })
                    }
                    CollectionOp::Filter | CollectionOp::Remove => {
                        let mut removed = "false".to_owned();
                        for slot in &mut slots {
                            let hit = format!("(and {} (= {} {}))", slot.active, slot.key, operands[0]);
                            if *op == CollectionOp::Filter {
                                slot.active = hit;
                            } else {
                                slot.active = format!(
                                    "(and {} (not (and (not {removed}) (= {} {}))))",
                                    slot.active, slot.key, operands[0]
                                );
                                removed = format!("(or {removed} {hit})");
                            }
                        }
                        Ok(Value::SymbolicCollection {
                            slots,
                            length: None,
                            ty: bounds.ty,
                        })
                    }
                    CollectionOp::SortAsc | CollectionOp::SortDesc if slots.len() <= 8 => {
                        Self::ordered_slots(&mut slots, *op == CollectionOp::SortDesc);
                        Ok(Value::SymbolicCollection {
                            slots,
                            length: None,
                            ty: bounds.ty,
                        })
                    }
                    CollectionOp::Add
                        if slots.len() < CONTENT_PROOF_SLOTS && (kind == CollectionKind::Seq || slots.len() < 8) =>
                    {
                        if kind == CollectionKind::Seq {
                            slots.push(CollectionSlot {
                                active: "true".to_owned(),
                                key: operands[0].clone(),
                                value: None,
                            });
                        } else {
                            let mut found = "false".to_owned();
                            for slot in &mut slots {
                                let hit = format!("(and {} (= {} {}))", slot.active, slot.key, operands[0]);
                                if kind == CollectionKind::Map {
                                    slot.value = Some(format!(
                                        "(ite {hit} {} {})",
                                        operands[1],
                                        slot.value.as_deref().ok_or("missing map entry")?
                                    ));
                                }
                                found = format!("(or {found} {hit})");
                            }
                            slots.push(CollectionSlot {
                                active: format!("(not {found})"),
                                key: operands[0].clone(),
                                value: operands.get(1).cloned(),
                            });
                            Self::ordered_slots(&mut slots, false);
                        }
                        Ok(Value::SymbolicCollection {
                            slots,
                            length: None,
                            ty: bounds.ty,
                        })
                    }
                    CollectionOp::Add
                    | CollectionOp::Group
                    | CollectionOp::Join
                    | CollectionOp::SortAsc
                    | CollectionOp::SortDesc => Ok(Value::BoundedCollection(bounds)),
                }
            }
            _ => Err("expected collection constructor or operation".into()),
        }
    }

    fn eval_bounded_collection(
        &mut self,
        expr: &Expr,
        vars: &HashMap<String, Value>,
        declarations: &[(String, Ty)],
        assumptions: &[String],
        obligations: bool,
    ) -> Result<Value, String> {
        let types = vars.iter().map(|(name, value)| (name.clone(), value.ty())).collect();
        let bounds = self.collection_bounds(expr, &types)?;
        match &expr.kind {
            ExprKind::Collection { items, .. } => {
                let (kind, key, value, _) = self.collection_shape(bounds.ty)?;
                let mut keys: Vec<String> = Vec::new();
                for (item, payload) in items {
                    let k = self.eval(item, vars, declarations, assumptions, obligations)?;
                    if obligations {
                        self.prove(
                            &format!("line {}: nominal collection key/element", item.line),
                            declarations,
                            assumptions,
                            self.bound(key, &k),
                        )?;
                    }
                    if kind != CollectionKind::Seq {
                        keys.push(k.scalar()?.to_owned());
                    }
                    if let Some(payload) = payload {
                        let v = self.eval(payload, vars, declarations, assumptions, obligations)?;
                        if obligations {
                            self.prove(
                                &format!("line {}: nominal Map payload", payload.line),
                                declarations,
                                assumptions,
                                self.bound(value.ok_or("unexpected Map payload")?, &v),
                            )?;
                        }
                    }
                }
                if obligations && keys.len() > 1 {
                    self.prove(
                        &format!("line {}: unique Set items or Map keys", expr.line),
                        declarations,
                        assumptions,
                        format!("(distinct {})", keys.join(" ")),
                    )?;
                }
            }
            ExprKind::CollectionOp {
                source, other, args, ..
            } => {
                self.eval(source, vars, declarations, assumptions, obligations)?;
                if let Some(other) = other {
                    self.eval(other, vars, declarations, assumptions, obligations)?;
                }
                let (_, key, value, _) = self.collection_shape(self.collection_bounds(source, &types)?.ty)?;
                for (i, arg) in args.iter().enumerate() {
                    let operand = self.eval(arg, vars, declarations, assumptions, obligations)?;
                    let nominal = if i == 1 {
                        value.ok_or("missing Map payload")?
                    } else {
                        key
                    };
                    if obligations {
                        self.prove(
                            &format!("line {}: nominal collection operand", arg.line),
                            declarations,
                            assumptions,
                            self.bound(nominal, &operand),
                        )?;
                    }
                }
            }
            _ => (),
        }
        Ok(Value::BoundedCollection(bounds))
    }

    fn eval(
        &mut self,
        expr: &Expr,
        vars: &HashMap<String, Value>,
        declarations: &[(String, Ty)],
        assumptions: &[String],
        obligations: bool,
    ) -> Result<Value, String> {
        let value = match &expr.kind {
            ExprKind::Int(value) => Value::Scalar {
                term: self.solver.number(*value),
                ty: Ty::Literal,
            },
            ExprKind::Bool(value) => Value::Scalar {
                term: value.to_string(),
                ty: Ty::Bool,
            },
            ExprKind::Text { ty, value } => Value::Scalar {
                term: smt_bytes(value.as_bytes()),
                ty: self.ty(ty)?,
            },
            ExprKind::Bytes { ty, value } => Value::Scalar {
                term: smt_bytes(value),
                ty: self.ty(ty)?,
            },
            ExprKind::CollectionOp {
                op: CollectionOp::Join, ..
            } => {
                if let Ok((ty, rows)) = self.join_const(expr) {
                    Value::Joined { rows, ty }
                } else {
                    self.eval_bounded_collection(expr, vars, declarations, assumptions, obligations)?
                }
            }
            ExprKind::Collection { .. } | ExprKind::CollectionOp { .. } => {
                if let Ok((ty, elements)) = self.collection_const(expr) {
                    match &expr.kind {
                        ExprKind::CollectionOp {
                            op: CollectionOp::Find,
                            result: Some(name),
                            args,
                            ..
                        } => {
                            let key = if let ExprKind::Int(n) = args[0].kind {
                                n
                            } else {
                                unreachable!()
                            };
                            let found = elements.iter().find(|item| item.0 == key);
                            let result_ty = self.ty(name)?;
                            let Ty::Named(i) = result_ty else {
                                return Err("find requires nominal Option".into());
                            };
                            let TypeShape::Option(payload) = &self.program.types[i].shape else {
                                return Err("find requires Option result".into());
                            };
                            let payload_ty = self.ty(payload)?;
                            Value::Sum {
                                tag: if found.is_some() { "1" } else { "0" }.to_owned(),
                                payloads: vec![
                                    None,
                                    found.map(|item| Value::Scalar {
                                        term: numeral(item.1.unwrap_or(item.0)),
                                        ty: payload_ty,
                                    }),
                                ],
                                ty: result_ty,
                            }
                        }
                        ExprKind::CollectionOp {
                            op: CollectionOp::Fold,
                            result: Some(name),
                            ..
                        } => {
                            let sum = elements.iter().try_fold(0i64, |total, item| {
                                total.checked_add(item.1.unwrap_or(item.0)).ok_or("fold overflow")
                            })?;
                            Value::Scalar {
                                term: numeral(sum),
                                ty: self.ty(name)?,
                            }
                        }
                        _ => Value::Collection { elements, ty },
                    }
                } else {
                    self.content_collection(expr, vars, declarations, assumptions, obligations)?
                }
            }
            ExprKind::Length { ty, value } => {
                let input = self.eval(value, vars, declarations, assumptions, obligations)?;
                let term = format!("(str.len {})", input.scalar()?);
                let to = self.ty(ty)?;
                if obligations {
                    self.prove(
                        &format!("line {}: length to {ty} range", expr.line),
                        declarations,
                        assumptions,
                        self.scalar_bound(to, &term),
                    )?;
                }
                Value::Scalar { term, ty: to }
            }
            ExprKind::Var(name) => vars
                .get(name)
                .cloned()
                .ok_or_else(|| format!("unknown variable {name}"))?,
            ExprKind::Variant { ty, case, payload } => {
                let ty = self.ty(ty)?;
                let (tag, expected) = self.variant(ty, case)?;
                let result = if let Some(payload) = payload {
                    let result = self.eval(payload, vars, declarations, assumptions, obligations)?;
                    let expected = expected.ok_or_else(|| "payload-free case forbids payload".to_owned())?;
                    if obligations {
                        self.prove(
                            &format!("line {}: constructor {case} payload range", expr.line),
                            declarations,
                            assumptions,
                            self.bound(expected, &result),
                        )?;
                    }
                    Some(result)
                } else if expected.is_some() {
                    return Err(format!("line {}: {case} requires a payload", expr.line));
                } else {
                    None
                };
                if self.sum(ty) {
                    let Ty::Named(i) = ty else { unreachable!() };
                    let mut payloads = vec![None; self.cases(i)?.len()];
                    payloads[tag] = result;
                    Value::Sum {
                        tag: tag.to_string(),
                        payloads,
                        ty,
                    }
                } else {
                    Value::Scalar {
                        term: tag.to_string(),
                        ty,
                    }
                }
            }
            ExprKind::Decimal {
                ty,
                negative,
                integral,
                fractional,
            } => {
                let ty = self.ty(ty)?;
                let Ty::Named(i) = ty else { unreachable!() };
                let TypeShape::Decimal { scale, .. } = self.program.types[i].shape else {
                    return Err("decimal type expected".to_owned());
                };
                let value = decimal_raw(*negative, *integral, fractional, scale)?;
                Value::Scalar {
                    term: numeral(value),
                    ty,
                }
            }
            ExprKind::BigInt { ty, decimal } => {
                let ty = self.ty(ty)?;
                let Ty::Named(i) = ty else { unreachable!() };
                let TypeShape::BigInt { bits } = self.program.types[i].shape else {
                    return Err("big integer type expected".to_owned());
                };
                let (negative, _) = bigint_limbs(bits, decimal)?;
                let digits = decimal.trim_start_matches('-').trim_start_matches('0');
                let digits = if digits.is_empty() { "0" } else { digits };
                let term = if negative {
                    format!("(- {digits})")
                } else {
                    digits.to_owned()
                };
                Value::Scalar { term, ty }
            }
            ExprKind::Rescale { ty, value } => {
                let input = self.eval(value, vars, declarations, assumptions, obligations)?;
                let Ty::Named(from) = input.ty() else {
                    return Err("rescale source must be decimal".to_owned());
                };
                let Ty::Named(target) = self.ty(ty)? else {
                    return Err("rescale target must be decimal".to_owned());
                };
                let TypeShape::Decimal { scale: from_scale, .. } = self.program.types[from].shape else {
                    return Err("rescale source must be decimal".to_owned());
                };
                let TypeShape::Decimal {
                    scale: target_scale, ..
                } = self.program.types[target].shape
                else {
                    return Err("rescale target must be decimal".to_owned());
                };
                let raw = input.scalar()?;
                let term = if from_scale <= target_scale {
                    let multiplier = 10_i64.pow(u32::from(target_scale - from_scale));
                    format!("(* {raw} {multiplier})")
                } else {
                    let divisor = 10_i64.pow(u32::from(from_scale - target_scale));
                    if obligations {
                        self.prove(
                            &format!("line {}: rescale to {ty} precision", expr.line),
                            declarations,
                            assumptions,
                            format!("(= (mod {raw} {divisor}) 0)"),
                        )?;
                    }
                    format!("(div {raw} {divisor})")
                };
                if obligations {
                    self.prove(
                        &format!("line {}: rescale to {ty} range and intermediate safety", expr.line),
                        declarations,
                        assumptions,
                        self.bound(
                            Ty::Named(target),
                            &Value::Scalar {
                                term: term.clone(),
                                ty: Ty::Named(target),
                            },
                        ),
                    )?;
                }
                Value::Scalar {
                    term,
                    ty: Ty::Named(target),
                }
            }
            ExprKind::Round { ty, value } => {
                let input = self.eval(value, vars, declarations, assumptions, obligations)?;
                let Ty::Named(from) = input.ty() else {
                    return Err("round source must be decimal".to_owned());
                };
                let Ty::Named(target) = self.ty(ty)? else {
                    return Err("round target must be decimal".to_owned());
                };
                let (
                    TypeShape::Decimal { scale: from_scale, .. },
                    TypeShape::Decimal {
                        scale: target_scale, ..
                    },
                ) = (&self.program.types[from].shape, &self.program.types[target].shape)
                else {
                    return Err("round requires decimal types".to_owned());
                };
                if from_scale <= target_scale {
                    return Err("round requires a strictly coarser target scale".to_owned());
                }
                let divisor = 10_i64.pow(u32::from(from_scale - target_scale));
                let half = divisor / 2;
                let raw = input.scalar()?;
                let term = format!(
                    "(ite (>= {raw} 0) (div (+ {raw} {half}) {divisor}) (- (div (+ (- {raw}) {half}) {divisor})))"
                );
                if obligations {
                    self.prove(
                        &format!("line {}: rounded decimal {ty} native range", expr.line),
                        declarations,
                        assumptions,
                        self.scalar_bound(Ty::Named(target), &term),
                    )?;
                }
                Value::Scalar {
                    term,
                    ty: Ty::Named(target),
                }
            }
            ExprKind::Multiply { ty, left, right } | ExprKind::Divide { ty, left, right } => {
                let divide = matches!(&expr.kind, ExprKind::Divide { .. });
                let a = self.eval(left, vars, declarations, assumptions, obligations)?;
                let b = self.eval(right, vars, declarations, assumptions, obligations)?;
                let Ty::Named(ti) = self.ty(ty)? else {
                    return Err("decimal result type expected".to_owned());
                };
                let (Ty::Named(ai), Ty::Named(bi)) = (a.ty(), b.ty()) else {
                    return Err("decimal inputs expected".to_owned());
                };
                let (
                    TypeShape::Decimal { scale: target, .. },
                    TypeShape::Decimal { scale: sa, .. },
                    TypeShape::Decimal { scale: sb, .. },
                ) = (
                    &self.program.types[ti].shape,
                    &self.program.types[ai].shape,
                    &self.program.types[bi].shape,
                )
                else {
                    return Err("multiply/divide requires three nominal decimal types".to_owned());
                };
                let (target, sa, sb) = (i32::from(*target), i32::from(*sa), i32::from(*sb));
                let left = a.scalar()?;
                let right = b.scalar()?;
                let base = if divide {
                    left.to_owned()
                } else {
                    format!("(* {left} {right})")
                };
                let power = if divide { sb + target - sa } else { target - sa - sb };
                let factor = 10_i128.pow(power.unsigned_abs());
                let (numerator, denominator) = if power >= 0 {
                    (
                        format!("(* {base} {factor})"),
                        if divide { right.to_owned() } else { "1".to_owned() },
                    )
                } else {
                    (
                        base,
                        if divide {
                            format!("(* {right} {factor})")
                        } else {
                            factor.to_string()
                        },
                    )
                };
                if obligations && divide {
                    self.prove(
                        &format!("line {}: decimal division requires nonzero divisor", expr.line),
                        declarations,
                        assumptions,
                        format!("(not (= {right} 0))"),
                    )?;
                }
                if obligations {
                    let max = bigint_max(127);
                    self.prove(
                        &format!("line {}: decimal i128 intermediate safety", expr.line),
                        declarations,
                        assumptions,
                        format!("(and (<= (- (+ {max} 1)) {numerator}) (<= {numerator} {max}))"),
                    )?;
                    self.prove(
                        &format!("line {}: exact decimal division or multiplication scale", expr.line),
                        declarations,
                        assumptions,
                        format!("(= (mod {numerator} {denominator}) 0)"),
                    )?;
                }
                let term = format!("(div {numerator} {denominator})");
                if obligations {
                    self.prove(
                        &format!("line {}: decimal {ty} result range", expr.line),
                        declarations,
                        assumptions,
                        self.scalar_bound(Ty::Named(ti), &term),
                    )?;
                }
                Value::Scalar {
                    term,
                    ty: Ty::Named(ti),
                }
            }
            ExprKind::Record { ty, fields } => {
                let ty = self.ty(ty)?;
                let Ty::Named(i) = ty else { unreachable!("named record") };
                let TypeShape::Record { fields: declared, .. } = &self.program.types[i].shape else {
                    return Err("record constructor requires record type".to_owned());
                };
                let mut values = Vec::with_capacity(declared.len());
                for field in declared {
                    let expr = &fields
                        .iter()
                        .find(|(name, _)| name == &field.name)
                        .ok_or_else(|| format!("missing field {}", field.name))?
                        .1;
                    let value = self.eval(expr, vars, declarations, assumptions, obligations)?;
                    if obligations {
                        self.prove(
                            &format!(
                                "line {}: record {} field {} range",
                                expr.line, self.program.types[i].name, field.name
                            ),
                            declarations,
                            assumptions,
                            self.bound(self.ty(&field.ty)?, &value),
                        )?;
                    }
                    values.push(value);
                }
                let record = Value::Record { fields: values, ty };
                if obligations {
                    for (name, term) in self.record_rules(&record, declarations, assumptions, true)? {
                        self.prove(
                            &format!(
                                "line {}: record {} preserves {}",
                                expr.line, self.program.types[i].name, name
                            ),
                            declarations,
                            assumptions,
                            term,
                        )?;
                    }
                }
                record
            }
            ExprKind::Member { value, field } => {
                if let ExprKind::Var(name) = &value.kind {
                    if !vars.contains_key(name) && self.types.contains_key(name) {
                        let ty = self.ty(name)?;
                        let (tag, payload) = self.variant(ty, field)?;
                        if payload.is_some() {
                            return Err(format!("{name}.{field} requires payload"));
                        }
                        if self.sum(ty) {
                            let Ty::Named(i) = ty else { unreachable!() };
                            return Ok(Value::Sum {
                                tag: tag.to_string(),
                                payloads: vec![None; self.cases(i)?.len()],
                                ty,
                            });
                        }
                        return Ok(Value::Scalar {
                            term: tag.to_string(),
                            ty,
                        });
                    }
                }
                let source = self.eval(value, vars, declarations, assumptions, obligations)?;
                let (index, _) = self.record_field(source.ty(), field)?;
                let Value::Record { fields, .. } = source else {
                    return Err("record field projection requires a record".to_owned());
                };
                fields
                    .into_iter()
                    .nth(index)
                    .ok_or_else(|| format!("missing record field {field}"))?
            }
            ExprKind::Convert { ty, value, .. } => {
                let input = self.eval(value, vars, declarations, assumptions, obligations)?;
                let to = self.ty(ty)?;
                if obligations {
                    self.prove(
                        &format!("line {}: conversion to {ty} range", expr.line),
                        declarations,
                        assumptions,
                        self.bound(to, &input),
                    )?;
                }
                Value::Scalar {
                    term: input.scalar()?.to_owned(),
                    ty: to,
                }
            }
            ExprKind::Unary { op, expr: inner } => {
                let v = self.eval(inner, vars, declarations, assumptions, obligations)?;
                let term = self
                    .solver
                    .app(if *op == UnaryOp::Neg { "-" } else { "not" }, v.scalar()?, None);
                if *op == UnaryOp::Neg && obligations {
                    self.prove(&format!("line {}: unary negation domain and native safety", expr.line), declarations, assumptions,
                        self.scalar_bound(if matches!(v.ty(), Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::BigInt { .. })) { v.ty() } else { Ty::Literal }, &term))?;
                }
                Value::Scalar { term, ty: v.ty() }
            }
            ExprKind::Binary { op, left, right } => {
                let l = self.eval(left, vars, declarations, assumptions, obligations)?;
                let mut right_assumptions = assumptions.to_vec();
                if *op == BinaryOp::And {
                    right_assumptions.push(l.scalar()?.to_owned());
                }
                if *op == BinaryOp::Or {
                    right_assumptions.push(self.solver.app("not", l.scalar()?, None));
                }
                let r = self.eval(right, vars, declarations, &right_assumptions, obligations)?;
                let ty = self.binary_type(*op, l.ty(), r.ty(), left, right)?;
                let term = if matches!(op, BinaryOp::Eq | BinaryOp::Ne) {
                    let equal = self.equality(&l, &r)?;
                    if *op == BinaryOp::Ne {
                        self.solver.app("not", &equal, None)
                    } else {
                        equal
                    }
                } else {
                    let symbol = match op {
                        BinaryOp::Add => "+",
                        BinaryOp::Sub => "-",
                        BinaryOp::Mul => "*",
                        BinaryOp::Lt => "<",
                        BinaryOp::Le => "<=",
                        BinaryOp::Gt => ">",
                        BinaryOp::Ge => ">=",
                        BinaryOp::And => "and",
                        BinaryOp::Or => "or",
                        _ => unreachable!(),
                    };
                    self.solver.app(symbol, l.scalar()?, Some(r.scalar()?))
                };
                if obligations && matches!(op, BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul) {
                    let safety = if matches!(ty, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::BigInt { .. }))
                    {
                        ty
                    } else {
                        Ty::Literal
                    };
                    self.prove(
                        &format!("line {}: arithmetic native capacity and nominal range", expr.line),
                        declarations,
                        assumptions,
                        self.scalar_bound(safety, &term),
                    )?;
                }
                Value::Scalar {
                    term,
                    ty: if matches!(op, BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul) {
                        ty
                    } else {
                        Ty::Bool
                    },
                }
            }
            ExprKind::Call { name, args } => {
                let program = self.program;
                let function = &program.functions[self.functions[name]];
                let mut locals = HashMap::new();
                for (arg, param) in args.iter().zip(&function.params) {
                    let value = self.eval(arg, vars, declarations, assumptions, obligations)?;
                    let ty = self.ty(&param.ty)?;
                    if obligations {
                        self.prove(
                            &format!("line {}: {name} argument {} range", expr.line, param.name),
                            declarations,
                            assumptions,
                            self.bound(ty, &value),
                        )?;
                    }
                    locals.insert(param.name.clone(), value);
                }
                for requirement in &function.requires {
                    let predicate = self.eval(&requirement.expr, &locals, declarations, assumptions, false)?;
                    if obligations {
                        self.prove(
                            &format!("line {}: {name} precondition {}", expr.line, requirement.name),
                            declarations,
                            assumptions,
                            predicate.scalar()?.to_owned(),
                        )?;
                    }
                }
                // Each callee body and postcondition is proved separately on its
                // declared, satisfiable precondition domain before native lowering.
                self.eval(&function.body, &locals, declarations, assumptions, false)?
            }
            ExprKind::If { condition, yes, no } => {
                let c = self.eval(condition, vars, declarations, assumptions, obligations)?;
                let condition = c.scalar()?;
                let mut yes_context = assumptions.to_vec();
                yes_context.push(condition.to_owned());
                let y = self.eval(yes, vars, declarations, &yes_context, obligations)?;
                let mut no_context = assumptions.to_vec();
                no_context.push(self.solver.app("not", condition, None));
                let n = self.eval(no, vars, declarations, &no_context, obligations)?;
                self.choose(condition, y, n)?
            }
            ExprKind::Match { value, arms } => {
                let v = self.eval(value, vars, declarations, assumptions, obligations)?;
                let mut encoded = Vec::new();
                for arm in arms {
                    let (case, payload_type) = self.variant(self.ty(&arm.ty)?, &arm.case)?;
                    let (scrutinee, payload) = match &v {
                        Value::Scalar { term, .. } => (term.as_str(), None),
                        Value::Sum { tag, payloads, .. } => (tag.as_str(), payloads[case].as_ref()),
                        Value::Record { .. }
                        | Value::Collection { .. }
                        | Value::Joined { .. }
                        | Value::BoundedCollection(_)
                        | Value::SymbolicCollection { .. }
                        | Value::BoundedOutput { .. } => {
                            return Err("opaque collection result cannot be matched in scalar proof".to_owned())
                        }
                    };
                    // Constructors only populate their selected payload. An
                    // absent payload makes this payload-bearing arm impossible.
                    if payload_type.is_some() && payload.is_none() {
                        continue;
                    }
                    let condition = self.solver.app("=", scrutinee, Some(&case.to_string()));
                    let mut context = assumptions.to_vec();
                    context.push(condition.clone());
                    let mut locals = vars.clone();
                    if let (Some(name), Some(_), Some(payload)) = (&arm.binding, payload_type, payload) {
                        locals.insert(name.clone(), payload.clone());
                    }
                    let result = self.eval(&arm.value, &locals, declarations, &context, obligations)?;
                    encoded.push((condition, result));
                }
                let (_, mut result) = encoded.pop().ok_or_else(|| "empty match".to_owned())?;
                while let Some((condition, value)) = encoded.pop() {
                    result = self.choose(&condition, value, result)?;
                }
                result
            }
        };
        Ok(value)
    }

    fn bindings(&mut self, fields: &[Field], prefix: &str, row: bool) -> Result<Bindings, String> {
        let mut vars = HashMap::new();
        let mut declarations = Vec::new();
        let mut assumptions = Vec::new();
        for (i, field) in fields.iter().enumerate() {
            let symbol = format!("{prefix}_{i}");
            let ty = self.ty(&field.ty)?;
            let name = if row {
                format!("row.{}", field.name)
            } else {
                field.name.clone()
            };
            let first = declarations.len();
            let value = self.symbolic(ty, &symbol, &mut declarations)?;
            for (declared, _) in &declarations[first..] {
                let source = match declared.strip_prefix(symbol.as_str()) {
                    Some("") => name.clone(),
                    Some(rest) if rest.starts_with('_') => format!("{name}{}", rest.replacen('_', ".", 1)),
                    _ => continue,
                };
                self.solver.names.insert(declared.clone(), source);
            }
            assumptions.push(self.bound(ty, &value));
            vars.insert(name, value);
        }
        for value in vars.values() {
            for (_, term) in self.record_rules(value, &declarations, &assumptions, true)? {
                assumptions.push(term);
            }
        }
        Ok((vars, declarations, assumptions))
    }

    fn multi_types(&self, transaction: &MultiTransition) -> Result<HashMap<String, Ty>, String> {
        let mut row_names = HashSet::new();
        let mut vars = self.fields(&transaction.params, "parameter", false, false)?;
        if !transaction.ensures.is_empty() && vars.contains_key("after") {
            return Err(format!("line {}: after parameter shadows post-state", transaction.line));
        }
        let scalar =
            |field: &Field| {
                field.ty == "Bool"
                    || self.program.types.iter().any(|ty| {
                        ty.name == field.ty && matches!(ty.shape, TypeShape::Range { .. } | TypeShape::Enum(_))
                    })
            };
        if transaction.params.iter().any(|field| !scalar(field)) {
            return Err(format!(
                "line {}: multi-row transaction parameters require scalar ABI",
                transaction.line
            ));
        }
        for row in &transaction.rows {
            unique(&mut row_names, &row.name, "transaction participant")?;
            if !transaction.ensures.is_empty() && row.name == "after" {
                return Err(format!("line {}: after participant shadows post-state", row.line));
            }
            if vars.contains_key(&row.name) {
                return Err(format!(
                    "line {}: participant/parameter name collision: {}",
                    row.line, row.name
                ));
            }
            let table = self
                .program
                .tables
                .iter()
                .find(|table| table.name == row.table)
                .ok_or_else(|| format!("line {}: unknown participant table {}", row.line, row.table))?;
            if table
                .fields
                .iter()
                .chain(table.transitions.iter().flat_map(|t| t.params.iter()))
                .any(|field| !scalar(field))
            {
                return Err(format!("line {}: multi-row participant requires scalar ABI", row.line));
            }
            for field in &table.fields {
                vars.insert(format!("{}.{}", row.name, field.name), self.ty(&field.ty)?);
            }
        }
        Ok(vars)
    }

    fn multi_obligations(&mut self, transaction: &MultiTransition) -> Result<(), String> {
        let program = self.program;
        let (mut old, mut declarations, mut assumptions) = self.bindings(&transaction.params, "param", false)?;
        for (ri, row) in transaction.rows.iter().enumerate() {
            let table = program.tables.iter().find(|table| table.name == row.table).unwrap();
            let (fields, d, ranges) = self.bindings(&table.fields, &format!("r{ri}"), true)?;
            if self.solver.evidence.is_some() {
                for ((symbol, _), field) in d.iter().zip(&table.fields) {
                    self.solver
                        .names
                        .insert(symbol.clone(), format!("{}.{}", row.name, field.name));
                }
            }
            declarations.extend(d);
            assumptions.extend(ranges.clone());
            for (name, value) in fields {
                old.insert(format!("{}{}", row.name, name.strip_prefix("row").unwrap()), value);
            }
            let local: HashMap<_, _> = table
                .fields
                .iter()
                .map(|field| {
                    let value = old[&format!("{}.{}", row.name, field.name)].clone();
                    (format!("row.{}", field.name), value)
                })
                .collect();
            for invariant in &table.invariants {
                let result = self.eval(&invariant.expr, &local, &declarations, &assumptions, true)?;
                assumptions.push(result.scalar()?.to_owned());
            }
        }
        for guard in &transaction.requires {
            let value = self.eval(&guard.expr, &old, &declarations, &assumptions, true)?;
            assumptions.push(value.scalar()?.to_owned());
        }
        self.solver.query(
            &format!(
                "line {}: transaction {} guard domain",
                transaction.line, transaction.name
            ),
            &declarations,
            &assumptions,
            None,
        )?;
        let mut next = old.clone();
        for assignment in &transaction.assignments {
            let row = transaction.rows.iter().find(|row| row.name == assignment.row).unwrap();
            let table = program.tables.iter().find(|table| table.name == row.table).unwrap();
            let field = table
                .fields
                .iter()
                .find(|field| field.name == assignment.field)
                .unwrap();
            let value = self.eval(&assignment.value, &old, &declarations, &assumptions, true)?;
            self.prove(
                &format!(
                    "line {}: transaction {} output {}.{} range",
                    assignment.line, transaction.name, row.name, field.name
                ),
                &declarations,
                &assumptions,
                self.bound(self.ty(&field.ty)?, &value),
            )?;
            next.insert(format!("{}.{}", row.name, field.name), value);
        }
        for row in &transaction.rows {
            let table = program.tables.iter().find(|table| table.name == row.table).unwrap();
            let local: HashMap<_, _> = table
                .fields
                .iter()
                .map(|field| {
                    (
                        format!("row.{}", field.name),
                        next[&format!("{}.{}", row.name, field.name)].clone(),
                    )
                })
                .collect();
            for invariant in &table.invariants {
                let result = self.eval(&invariant.expr, &local, &declarations, &assumptions, true)?;
                self.prove(
                    &format!(
                        "line {}: transaction {} preserves {}.{}",
                        invariant.line, transaction.name, row.name, invariant.name
                    ),
                    &declarations,
                    &assumptions,
                    result.scalar()?.to_owned(),
                )?;
            }
        }
        for preserve in &transaction.preserves {
            let before = self.eval(&preserve.expr, &old, &declarations, &assumptions, true)?;
            let after = self.eval(&preserve.expr, &next, &declarations, &assumptions, true)?;
            self.prove(
                &format!(
                    "line {}: transaction {} preserves {}",
                    preserve.line, transaction.name, preserve.name
                ),
                &declarations,
                &assumptions,
                self.solver.app("=", before.scalar()?, Some(after.scalar()?)),
            )?;
        }
        if !transaction.ensures.is_empty() {
            let mut post_vars = old;
            for row in &transaction.rows {
                let table = program.tables.iter().find(|table| table.name == row.table).unwrap();
                for field in &table.fields {
                    let name = format!("{}.{}", row.name, field.name);
                    post_vars.insert(format!("after.{name}"), next[&name].clone());
                }
            }
            for postcondition in &transaction.ensures {
                let term = self.eval(&postcondition.expr, &post_vars, &declarations, &assumptions, true)?;
                self.prove(
                    &format!(
                        "line {}: transaction {} postcondition {}",
                        postcondition.line, transaction.name, postcondition.name
                    ),
                    &declarations,
                    &assumptions,
                    term.scalar()?.to_owned(),
                )?;
            }
        }
        Ok(())
    }

    fn schema(&self) -> Result<(), String> {
        let version = self.program.tables.first().and_then(|table| table.version).unwrap_or(0);
        if !(0..=i32::MAX as i64).contains(&version) {
            return Err("SQLite schema version must be 0..2147483647".into());
        }
        for table in &self.program.tables {
            if table.version.unwrap_or(0) != version {
                return Err(format!(
                    "line {}: all tables must declare the same database schema version",
                    table.line
                ));
            }
            let mut indexes = HashSet::new();
            for columns in table.uniques.iter().chain(table.indexes.iter()) {
                let mut seen = HashSet::new();
                for name in columns {
                    if name != "id" && !table.fields.iter().any(|field| field.name == *name) {
                        return Err(format!(
                            "line {}: unknown indexed field {}.{}",
                            table.line, table.name, name
                        ));
                    }
                    if !seen.insert(name) {
                        return Err(format!("line {}: repeated indexed field {name}", table.line));
                    }
                }
                if !indexes.insert(columns) {
                    return Err(format!("line {}: duplicate index on {}", table.line, table.name));
                }
            }
            for relation in &table.foreign_keys {
                if relation.fields.len() != relation.target_fields.len() {
                    return Err(format!("line {}: foreign key arity mismatch", relation.line));
                }
                let target = self
                    .program
                    .tables
                    .iter()
                    .find(|other| other.name == relation.target)
                    .ok_or_else(|| format!("line {}: unknown referenced table {}", relation.line, relation.target))?;
                if !(relation.target_fields.len() == 1 && relation.target_fields[0] == "id")
                    && !target.uniques.contains(&relation.target_fields)
                {
                    return Err(format!(
                        "line {}: foreign key target must have an exact unique key",
                        relation.line
                    ));
                }
                let mut seen = HashSet::new();
                for (source, referenced) in relation.fields.iter().zip(&relation.target_fields) {
                    if !seen.insert(source) {
                        return Err(format!("line {}: repeated foreign key field {source}", relation.line));
                    }
                    let source_ty = table
                        .fields
                        .iter()
                        .find(|field| field.name == *source)
                        .map(|field| field.ty.as_str())
                        .or_else(|| (source == "id").then_some("id"))
                        .ok_or_else(|| format!("line {}: unknown foreign key field {source}", relation.line))?;
                    let target_ty = target
                        .fields
                        .iter()
                        .find(|field| field.name == *referenced)
                        .map(|field| field.ty.as_str())
                        .or_else(|| (referenced == "id").then_some("id"))
                        .ok_or_else(|| format!("line {}: unknown referenced field {referenced}", relation.line))?;
                    if source_ty != target_ty
                        && !(referenced == "id"
                            && source_ty != "id"
                            && matches!(self.program.types.iter().find(|ty| ty.name == source_ty).map(|ty| &ty.shape),
                            Some(TypeShape::Range { min, .. }) if *min >= 0))
                    {
                        return Err(format!(
                            "line {}: nominal foreign key type mismatch {source_ty} vs {target_ty}",
                            relation.line
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    // Enumerate mandatory results in finite values, including results guarded
    // by a sum case. The type graph is checked acyclic before this walk.
    fn result_paths(&self, ty: Ty, prefix: &mut Vec<ResultPath>, out: &mut Vec<Vec<ResultPath>>) {
        let Ty::Named(i) = ty else {
            return;
        };
        match &self.program.types[i].shape {
            TypeShape::Result { ok, err } => {
                out.push(prefix.clone());
                for (case, payload) in [("Ok", ok), ("Err", err)] {
                    prefix.push(ResultPath::Case(case.to_owned()));
                    self.result_paths(self.ty(payload).expect("validated payload"), prefix, out);
                    prefix.pop();
                }
            }
            TypeShape::Option(payload) => {
                prefix.push(ResultPath::Case("Some".to_owned()));
                self.result_paths(self.ty(payload).expect("validated payload"), prefix, out);
                prefix.pop();
            }
            TypeShape::Variant(cases) => {
                for case in cases {
                    if let Some(payload) = &case.payload {
                        prefix.push(ResultPath::Case(case.name.clone()));
                        self.result_paths(self.ty(payload).expect("validated payload"), prefix, out);
                        prefix.pop();
                    }
                }
            }
            TypeShape::Record { fields, .. } => {
                for field in fields {
                    prefix.push(ResultPath::Field(field.name.clone()));
                    self.result_paths(self.ty(&field.ty).expect("validated field"), prefix, out);
                    prefix.pop();
                }
            }
            _ => (),
        }
    }

    fn result_analysis(&self, params: &[Field]) -> Result<ResultFlow, String> {
        let mut state = ResultFlow {
            vars: HashMap::new(),
            active: HashSet::new(),
            fresh: HashSet::new(),
            handled: HashSet::new(),
            value: Vec::new(),
            truth: None,
        };
        let mut next = 0;
        for param in params {
            let mut paths = Vec::new();
            self.result_paths(self.ty(&param.ty)?, &mut Vec::new(), &mut paths);
            let mut value = Vec::new();
            for path in paths {
                state.active.insert(next);
                value.push(ResultObligation { origin: next, path });
                next += 1;
            }
            state.vars.insert(param.name.clone(), value);
        }
        Ok(state)
    }

    fn must_handle_function(&self, function: &Function) -> Result<(), String> {
        let initial = self.result_analysis(&function.params)?;
        let mut analysis = ResultAnalysis {
            checker: self,
            next: initial.active.len(),
        };
        let states = analysis.guards(&function.requires, vec![initial])?;
        for mut state in analysis.expression(&function.body, states)? {
            // The body must deliver independently of any postcondition.
            analysis.deliver(&state, &state.value, function.line)?;
            if !function.ensures.is_empty() {
                state.vars.insert("result".to_owned(), std::mem::take(&mut state.value));
                analysis.guards(&function.ensures, vec![state])?;
            }
        }
        Ok(())
    }

    fn must_handle_transition(&self, transition: &Transition) -> Result<(), String> {
        let initial = self.result_analysis(&transition.params)?;
        let mut analysis = ResultAnalysis {
            checker: self,
            next: initial.active.len(),
        };
        let states = analysis.guards(&transition.requires, vec![initial])?;
        let mut paths = states.into_iter().map(|state| (state, Vec::new())).collect::<Vec<_>>();
        for assignment in &transition.assignments {
            let mut following = Vec::new();
            for (state, stored) in paths {
                for mut evaluated in analysis.expression(&assignment.value, vec![state])? {
                    let mut all = stored.clone();
                    all.append(&mut evaluated.value);
                    following.push((evaluated, all));
                }
            }
            paths = following;
        }
        for (state, stored) in paths {
            analysis.deliver(&state, &stored, transition.line)?;
        }
        Ok(())
    }

    fn validate(&self) -> Result<(), String> {
        self.schema()?;
        for (i, decl) in self.program.types.iter().enumerate() {
            if let TypeShape::Record { fields, invariants } = &decl.shape {
                self.fields(fields, "record field", false, true)?;
                let mut names = HashSet::new();
                let vars = HashMap::from([("value".to_owned(), Ty::Named(i))]);
                for rule in invariants {
                    unique(&mut names, &rule.name, "record invariant")?;
                    if !Self::record_rule_safe(&rule.expr) {
                        return Err(format!(
                            "line {}: record invariants cannot construct records or call functions",
                            rule.line
                        ));
                    }
                    self.unify(self.infer(&rule.expr, &vars)?, Ty::Bool)?;
                }
            }
        }
        for function in &self.program.functions {
            let vars = self.fields(&function.params, "pure parameter", false, true)?;
            if matches!(self.ty(&function.result)?, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::Secret { .. }))
            {
                return Err(format!(
                    "line {}: ordinary function cannot return Secret; use checked crypto consumption",
                    function.line
                ));
            }
            if vars.contains_key("result") && !function.ensures.is_empty() {
                return Err(format!("line {}: result is reserved for postconditions", function.line));
            }
            let mut names = HashSet::new();
            for requirement in &function.requires {
                unique(&mut names, &requirement.name, "precondition")?;
                self.unify(self.infer(&requirement.expr, &vars)?, Ty::Bool)?;
            }
            self.unify(self.infer(&function.body, &vars)?, self.ty(&function.result)?)?;
            let mut post_vars = vars.clone();
            post_vars.insert("result".to_owned(), self.ty(&function.result)?);
            for postcondition in &function.ensures {
                unique(&mut names, &postcondition.name, "postcondition")?;
                self.unify(self.infer(&postcondition.expr, &post_vars)?, Ty::Bool)?;
            }
            for param in &function.params {
                if matches!(self.ty(&param.ty)?, Ty::Named(i) if matches!(self.program.types[i].shape, TypeShape::Collection { .. }))
                    && Self::collection_uses(&function.body, &param.name) > 1
                {
                    return Err(format!(
                        "line {}: owned collection parameter {} is used after move",
                        function.line, param.name
                    ));
                }
            }
        }
        for client in &self.program.clients {
            self.fields(&client.request, "client request field", false, true)?;
            self.fields(&client.response, "client response field", false, true)?;
            if client.response.is_empty() || (client.method == "GET" && !client.request.is_empty()) {
                return Err(format!(
                    "line {}: GET cannot have a request body and client response must have fields",
                    client.line
                ));
            }
        }
        for table in &self.program.tables {
            let fields = self.fields(&table.fields, "field", true, true)?;
            if let Some(owner) = &table.owner {
                let ty = fields
                    .get(owner)
                    .ok_or_else(|| format!("line {}: unknown ownership field {owner}", table.line))?;
                match ty {
                    Ty::Named(i) if matches!(&self.program.types[*i].shape, TypeShape::Range { min, .. } if *min >= 0) =>
                        {}
                    _ => {
                        return Err(format!(
                            "line {}: ownership field {owner} requires a nonnegative Int range",
                            table.line
                        ))
                    }
                }
            }
            if let Some(tenant) = &table.tenant {
                let ty = fields
                    .get(tenant)
                    .ok_or_else(|| format!("line {}: unknown tenant field {tenant}", table.line))?;
                match ty {
                    Ty::Named(i) if matches!(&self.program.types[*i].shape, TypeShape::Range { min, .. } if *min >= 0) =>
                        {}
                    _ => {
                        return Err(format!(
                            "line {}: tenant field {tenant} requires a nonnegative Int range",
                            table.line
                        ))
                    }
                }
            }
            if table.tenant.is_some() && table.owner.is_none() && table.policies.is_empty() {
                return Err(format!(
                    "line {}: tenant-only table requires an explicit access policy",
                    table.line
                ));
            }
            for policy in &table.policies {
                if policy.role < 0 {
                    return Err(format!("line {}: negative role in policy", policy.line));
                }
                if !matches!(policy.action.as_str(), "read" | "write") {
                    return Err(format!("line {}: invalid policy action", policy.line));
                }
                if let Some((field, value)) = &policy.attribute {
                    let ty = fields
                        .get(field)
                        .ok_or_else(|| format!("line {}: unknown policy attribute field {field}", policy.line))?;
                    match ty {
                        Ty::Named(i) if matches!(&self.program.types[*i].shape, TypeShape::Range { min,max } if *min <= *value && *value <= *max) =>
                            {}
                        _ => {
                            return Err(format!(
                                "line {}: policy attribute {field} requires an in-range nominal integer",
                                policy.line
                            ))
                        }
                    }
                }
            }
            let row: HashMap<_, _> = fields.iter().map(|(n, t)| (format!("row.{n}"), *t)).collect();
            let mut invariants = HashSet::new();
            for invariant in &table.invariants {
                unique(&mut invariants, &invariant.name, "invariant")?;
                self.unify(self.infer(&invariant.expr, &row)?, Ty::Bool)?;
            }
            let mut transitions = HashSet::new();
            for transition in &table.transitions {
                unique(&mut transitions, &transition.name, "transition")?;
                let mut vars = self.fields(&transition.params, "parameter", false, true)?;
                if !transition.ensures.is_empty() && vars.contains_key("after") {
                    return Err(format!("line {}: after parameter shadows post-state", transition.line));
                }
                vars.extend(row.clone());
                let mut guards = HashSet::new();
                for guard in &transition.requires {
                    unique(&mut guards, &guard.name, "guard")?;
                    self.unify(self.infer(&guard.expr, &vars)?, Ty::Bool)?;
                }
                if !transition.ensures.is_empty() {
                    let mut post_vars = vars.clone();
                    for (field, ty) in &fields {
                        post_vars.insert(format!("after.row.{field}"), *ty);
                    }
                    for postcondition in &transition.ensures {
                        unique(&mut guards, &postcondition.name, "postcondition")?;
                        self.unify(self.infer(&postcondition.expr, &post_vars)?, Ty::Bool)?;
                    }
                }
                let mut assignments = HashSet::new();
                for assignment in &transition.assignments {
                    if table.tenant.as_ref() == Some(&assignment.field) {
                        return Err(format!(
                            "line {}: cannot assign immutable tenant field {}",
                            assignment.line, assignment.field
                        ));
                    }
                    if table.owner.as_ref() == Some(&assignment.field) {
                        return Err(format!(
                            "line {}: cannot assign immutable ownership field {}",
                            assignment.line, assignment.field
                        ));
                    }
                    unique(&mut assignments, &assignment.field, "assignment")?;
                    let ty = fields
                        .get(&assignment.field)
                        .ok_or_else(|| format!("unknown field {}", assignment.field))?;
                    self.unify(self.infer(&assignment.value, &vars)?, *ty)?;
                }
            }
        }
        let mut query_names = HashSet::new();
        for query in &self.program.queries {
            unique(&mut query_names, &query.name, "query")?;
            if query.limit == 0
                || query.limit > 100
                || query.project.is_empty()
                || query.order.is_empty()
                || !matches!(query.cardinality, QueryCardinality::Many) && query.limit != 1
            {
                return Err(format!(
                    "line {}: invalid query limit/cardinality/selection",
                    query.line
                ));
            }
            let root = self
                .program
                .tables
                .iter()
                .find(|table| table.name == query.table)
                .ok_or_else(|| format!("line {}: unknown query table {}", query.line, query.table))?;
            let joined = query
                .join
                .as_ref()
                .map(|name| {
                    self.program
                        .tables
                        .iter()
                        .find(|table| table.name == *name)
                        .ok_or_else(|| format!("line {}: unknown query join {}", query.line, name))
                })
                .transpose()?;
            // Query field kinds are checked at admission; runtime decodes each
            // stored column via its descriptor rather than a scalar slot.
            if let Some(target) = joined {
                if root.foreign_keys.iter().filter(|fk| fk.target == target.name).count() != 1 {
                    return Err(format!(
                        "line {}: join requires exactly one declared foreign-key edge",
                        query.line
                    ));
                }
            }
            let mut filters = HashSet::new();
            for (part, names) in [
                ("filter", &query.filters),
                ("projection", &query.project),
                ("order", &query.order),
            ] {
                for name in names {
                    let (alias, field) = name.split_once('.').unwrap_or(("a", name));
                    let table = match alias {
                        "a" => root,
                        "b" => joined.ok_or_else(|| format!("line {}: query join alias requires join", query.line))?,
                        _ => return Err(format!("line {}: invalid query field alias", query.line)),
                    };
                    if field != "id" && !table.fields.iter().any(|candidate| candidate.name == field) {
                        return Err(format!("line {}: unknown query {part} field {name}", query.line));
                    }
                    if part == "filter" && !filters.insert(name) {
                        return Err(format!("line {}: duplicate query filter", query.line));
                    }
                    if part == "order" && field != "id" {
                        let kind = self.program.types.iter().find(|ty| {
                            table
                                .fields
                                .iter()
                                .any(|candidate| candidate.name == field && candidate.ty == ty.name)
                        });
                        if !kind.is_some_and(|ty| {
                            matches!(
                                ty.shape,
                                TypeShape::Range { .. } | TypeShape::Enum(_) | TypeShape::Decimal { .. }
                            )
                        }) && !table
                            .fields
                            .iter()
                            .any(|candidate| candidate.name == field && candidate.ty == "Bool")
                        {
                            return Err(format!(
                                "line {}: query ordering this typed field is unsupported",
                                query.line
                            ));
                        }
                    }
                }
            }
            if let Some(aggregate) = &query.aggregate {
                if !matches!(query.cardinality, QueryCardinality::Many) {
                    return Err(format!("line {}: aggregate requires many cardinality", query.line));
                }
                if let QueryAggregate::Sum(name) = aggregate {
                    if !query.project.contains(name) {
                        return Err(format!("line {}: sum field must be projected", query.line));
                    }
                    let (alias, field) = name.split_once('.').unwrap_or(("a", name));
                    let table = if alias == "a" {
                        root
                    } else {
                        joined.expect("validated projected alias")
                    };
                    let ty = table
                        .fields
                        .iter()
                        .find(|candidate| candidate.name == field)
                        .map(|field| field.ty.as_str());
                    if field != "id"
                        && !ty.is_some_and(|name| {
                            self.program
                                .types
                                .iter()
                                .any(|decl| decl.name == name && matches!(decl.shape, TypeShape::Range { .. }))
                        })
                    {
                        return Err(format!("line {}: sum requires an integer field", query.line));
                    }
                }
            }
        }
        let mut paths = HashSet::new();
        for route in &self.program.routes {
            if route.version == 0
                || route.body_limit == 0
                || route.body_limit > 65536
                || !matches!(
                    route.format.as_str(),
                    "json" | "form" | "cbor" | "multipart" | "base64_cbor"
                )
                || !matches!(route.method.as_str(), "GET" | "POST")
            {
                return Err(format!(
                    "line {}: invalid route version, method, format or body_limit",
                    route.line
                ));
            }
            let table = self
                .program
                .tables
                .iter()
                .find(|table| table.name == route.table)
                .ok_or_else(|| format!("line {}: unknown route table {}", route.line, route.table))?;
            let fields = match (&*route.method, &route.transition) {
                ("GET", None) => &[][..],
                ("POST", None) => table.fields.as_slice(),
                ("POST", Some(name)) => table
                    .transitions
                    .iter()
                    .find(|t| &t.name == name)
                    .ok_or_else(|| format!("line {}: unknown route transition {}", route.line, name))?
                    .params
                    .as_slice(),
                _ => return Err(format!("line {}: route method does not match operation", route.line)),
            };
            if route.stream && (route.method != "GET" || route.format != "json") {
                return Err(format!("line {}: stream requires JSON GET route", route.line));
            }
            if route.method == "GET" && (route.format != "json" || route.body_limit != 65536) {
                return Err(format!(
                    "line {}: GET route has no body format or body limit",
                    route.line
                ));
            }
            let mut locations = HashSet::new();
            for (list, label) in [(&route.query, "query"), (&route.headers, "header")] {
                for field in list {
                    if !locations.insert(field.name.as_str())
                        || !fields
                            .iter()
                            .any(|param| param.name == field.name && param.ty == field.ty)
                        || (label == "header" && field.name.eq_ignore_ascii_case("Authorization"))
                    {
                        return Err(format!(
                            "line {}: unknown, duplicate or mismatched route {label} parameter {}",
                            field.line, field.name
                        ));
                    }
                }
            }
            if matches!(route.format.as_str(), "form" | "multipart")
                && route
                    .transition
                    .as_deref()
                    .and_then(|name| table.transitions.iter().find(|t| t.name == name))
                    .is_some_and(|t| t.keyed)
                && fields
                    .iter()
                    .any(|field| field.name == "key" && !locations.contains("key"))
            {
                return Err(format!(
                    "line {}: keyed form/multipart body parameter 'key' collides with envelope key",
                    route.line
                ));
            }
            if !paths.insert((
                route.version,
                route.table.as_str(),
                route.transition.as_deref(),
                route.method.as_str(),
            )) {
                return Err(format!("line {}: duplicate versioned route", route.line));
            }
        }
        let mut transaction_names = HashSet::new();
        for transaction in &self.program.transactions {
            unique(&mut transaction_names, &transaction.name, "transaction")?;
            if transaction.rows.len() < 2 {
                return Err(format!("line {}: transaction requires two rows", transaction.line));
            }
            let vars = self.multi_types(transaction)?;
            for row in &transaction.rows {
                let table = self
                    .program
                    .tables
                    .iter()
                    .find(|table| table.name == row.table)
                    .ok_or_else(|| format!("line {}: unknown transaction table {}", row.line, row.table))?;
                if table.transitions.iter().any(|transition| transition.fence.is_some()) {
                    return Err(format!(
                        "line {}: transaction on fenced table {} requires a coordinator lease protocol",
                        transaction.line, table.name
                    ));
                }
            }
            let mut guards = HashSet::new();
            for guard in &transaction.requires {
                unique(&mut guards, &guard.name, "guard")?;
                self.unify(self.infer(&guard.expr, &vars)?, Ty::Bool)?;
            }
            let mut preserves = HashSet::new();
            for preserve in &transaction.preserves {
                unique(&mut preserves, &preserve.name, "preserve")?;
                let ty = self.infer(&preserve.expr, &vars)?;
                if self.sum(ty) {
                    return Err(format!("line {}: preserve requires scalar", preserve.line));
                }
            }
            if !transaction.ensures.is_empty() {
                let mut post_vars = vars.clone();
                for row in &transaction.rows {
                    let table = self
                        .program
                        .tables
                        .iter()
                        .find(|table| table.name == row.table)
                        .unwrap();
                    for field in &table.fields {
                        post_vars.insert(format!("after.{}.{}", row.name, field.name), self.ty(&field.ty)?);
                    }
                }
                for postcondition in &transaction.ensures {
                    unique(&mut guards, &postcondition.name, "postcondition")?;
                    if preserves.contains(&postcondition.name) {
                        return Err(format!(
                            "line {}: duplicate postcondition {}",
                            postcondition.line, postcondition.name
                        ));
                    }
                    self.unify(self.infer(&postcondition.expr, &post_vars)?, Ty::Bool)?;
                }
            }
            let mut assignments = HashSet::new();
            for assignment in &transaction.assignments {
                let row = transaction
                    .rows
                    .iter()
                    .find(|row| row.name == assignment.row)
                    .ok_or_else(|| format!("line {}: unknown participant {}", assignment.line, assignment.row))?;
                let table = self
                    .program
                    .tables
                    .iter()
                    .find(|table| table.name == row.table)
                    .unwrap();
                if table.tenant.as_ref() == Some(&assignment.field) {
                    return Err(format!(
                        "line {}: cannot assign immutable tenant field {}",
                        assignment.line, assignment.field
                    ));
                }
                if table.owner.as_ref() == Some(&assignment.field) {
                    return Err(format!(
                        "line {}: cannot assign immutable ownership field {}",
                        assignment.line, assignment.field
                    ));
                }
                let name = format!("{}.{}", row.name, assignment.field);
                if !assignments.insert(name.clone()) {
                    return Err(format!("line {}: duplicate assignment {name}", assignment.line));
                }
                let ty = vars
                    .get(&name)
                    .ok_or_else(|| format!("line {}: unknown field {name}", assignment.line))?;
                self.unify(self.infer(&assignment.value, &vars)?, *ty)?;
            }
        }
        let mut marks = vec![0; self.program.functions.len()];
        for i in 0..marks.len() {
            self.visit_function(i, &mut marks)?;
        }
        // Result provenance is irrelevant when no Result type exists: no
        // parameter, function return, record/variant payload, or constructed
        // value can contain one. Avoid exponential Boolean path expansion in
        // ordinary scalar/record programs.
        let has_result = self
            .program
            .types
            .iter()
            .any(|decl| matches!(decl.shape, TypeShape::Result { .. }));
        if has_result {
            // Analyze call bodies only after type checking and rejecting cycles;
            // provenance expansion otherwise recurses forever on an invalid call graph.
            for function in &self.program.functions {
                self.must_handle_function(function)?;
            }
            for table in &self.program.tables {
                for transition in &table.transitions {
                    self.must_handle_transition(transition)?;
                }
            }
        }
        Ok(())
    }

    // Owned collections move by value. Alternatives are exclusive paths;
    // sequential uses and two arguments in one call are not.
    fn collection_uses(expr: &Expr, target: &str) -> usize {
        let count = |value: &Expr| Self::collection_uses(value, target);
        match &expr.kind {
            ExprKind::Var(name) => usize::from(name == target),
            ExprKind::Variant { payload, .. } => payload.as_deref().map_or(0, count),
            ExprKind::Record { fields, .. } => fields.iter().map(|(_, value)| count(value)).sum(),
            ExprKind::Collection { items, .. } => items
                .iter()
                .map(|(key, value)| count(key) + value.as_ref().map_or(0, count))
                .sum(),
            ExprKind::CollectionOp {
                source, other, args, ..
            } => count(source) + other.as_deref().map_or(0, count) + args.iter().map(count).sum::<usize>(),
            ExprKind::Member { value, .. }
            | ExprKind::Convert { value, .. }
            | ExprKind::Rescale { value, .. }
            | ExprKind::Round { value, .. }
            | ExprKind::Length { value, .. }
            | ExprKind::Unary { expr: value, .. } => count(value),
            ExprKind::Binary { left, right, .. }
            | ExprKind::Multiply { left, right, .. }
            | ExprKind::Divide { left, right, .. } => count(left) + count(right),
            ExprKind::Call { args, .. } => args.iter().map(count).sum(),
            ExprKind::If { condition, yes, no } => count(condition) + count(yes).max(count(no)),
            ExprKind::Match { value, arms } => {
                count(value) + arms.iter().map(|arm| count(&arm.value)).max().unwrap_or(0)
            }
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Decimal { .. }
            | ExprKind::BigInt { .. }
            | ExprKind::Text { .. }
            | ExprKind::Bytes { .. } => 0,
        }
    }

    fn visit_function(&self, index: usize, marks: &mut [u8]) -> Result<(), String> {
        match marks[index] {
            1 => {
                return Err(format!(
                    "line {}: recursive pure call graph at {}",
                    self.program.functions[index].line, self.program.functions[index].name
                ))
            }
            2 => return Ok(()),
            _ => (),
        }
        marks[index] = 1;
        self.visit_calls(&self.program.functions[index].body, marks)?;
        for contract in &self.program.functions[index].requires {
            self.visit_calls(&contract.expr, marks)?;
        }
        for contract in &self.program.functions[index].ensures {
            self.visit_calls(&contract.expr, marks)?;
        }
        marks[index] = 2;
        Ok(())
    }

    fn visit_calls(&self, expr: &Expr, marks: &mut [u8]) -> Result<(), String> {
        match &expr.kind {
            ExprKind::Variant {
                payload: Some(payload), ..
            } => self.visit_calls(payload, marks)?,
            ExprKind::Record { fields, .. } => {
                for (_, value) in fields {
                    self.visit_calls(value, marks)?;
                }
            }
            ExprKind::Collection { items, .. } => {
                for (key, value) in items {
                    self.visit_calls(key, marks)?;
                    if let Some(value) = value {
                        self.visit_calls(value, marks)?;
                    }
                }
            }
            ExprKind::CollectionOp {
                source, other, args, ..
            } => {
                self.visit_calls(source, marks)?;
                if let Some(other) = other {
                    self.visit_calls(other, marks)?;
                }
                for arg in args {
                    self.visit_calls(arg, marks)?;
                }
            }
            ExprKind::Member { value, .. } => self.visit_calls(value, marks)?,
            ExprKind::Convert { value, .. } => self.visit_calls(value, marks)?,
            ExprKind::Rescale { value, .. } => self.visit_calls(value, marks)?,
            ExprKind::Round { value, .. } => self.visit_calls(value, marks)?,
            ExprKind::Length { value, .. } => self.visit_calls(value, marks)?,
            ExprKind::Multiply { left, right, .. } | ExprKind::Divide { left, right, .. } => {
                self.visit_calls(left, marks)?;
                self.visit_calls(right, marks)?;
            }
            ExprKind::Call { name, args } => {
                self.visit_function(self.functions[name], marks)?;
                for arg in args {
                    self.visit_calls(arg, marks)?;
                }
            }
            ExprKind::Unary { expr, .. } => self.visit_calls(expr, marks)?,
            ExprKind::Binary { left, right, .. } => {
                self.visit_calls(left, marks)?;
                self.visit_calls(right, marks)?;
            }
            ExprKind::If { condition, yes, no } => {
                self.visit_calls(condition, marks)?;
                self.visit_calls(yes, marks)?;
                self.visit_calls(no, marks)?;
            }
            ExprKind::Match { value, arms } => {
                self.visit_calls(value, marks)?;
                for arm in arms {
                    self.visit_calls(&arm.value, marks)?;
                }
            }
            _ => (),
        }
        Ok(())
    }

    fn obligations(&mut self) -> Result<(), String> {
        let program = self.program;
        for (i, decl) in program.types.iter().enumerate() {
            if matches!(decl.shape, TypeShape::Record { .. }) {
                let ty = Ty::Named(i);
                let mut declarations = Vec::new();
                let value = self.symbolic(ty, "record", &mut declarations)?;
                let mut domain = vec![self.bound(ty, &value)];
                for (_, term) in self.record_rules(&value, &declarations, &domain, true)? {
                    domain.push(term);
                }
                self.solver.query(
                    &format!("line {}: record {} invariant domain", decl.line, decl.name),
                    &declarations,
                    &domain,
                    None,
                )?;
            }
        }
        for function in &program.functions {
            let (vars, declarations, mut assumptions) = self.bindings(&function.params, "param", false)?;
            for requirement in &function.requires {
                let term = self.eval(&requirement.expr, &vars, &declarations, &assumptions, true)?;
                assumptions.push(term.scalar()?.to_owned());
            }
            self.solver.query(
                &format!("line {}: function {} precondition domain", function.line, function.name),
                &declarations,
                &assumptions,
                None,
            )?;
            let result = self.eval(&function.body, &vars, &declarations, &assumptions, true)?;
            self.prove(
                &format!("line {}: function {} result range", function.line, function.name),
                &declarations,
                &assumptions,
                self.bound(self.ty(&function.result)?, &result),
            )?;
            let mut post_vars = vars.clone();
            post_vars.insert("result".to_owned(), result);
            for postcondition in &function.ensures {
                let term = self.eval(&postcondition.expr, &post_vars, &declarations, &assumptions, true)?;
                self.prove(
                    &format!(
                        "line {}: function {} postcondition {}",
                        postcondition.line, function.name, postcondition.name
                    ),
                    &declarations,
                    &assumptions,
                    term.scalar()?.to_owned(),
                )?;
            }
        }
        for table in &program.tables {
            let (row, row_declarations, ranges) = self.bindings(&table.fields, "row", true)?;
            let mut domain = ranges.clone();
            for invariant in &table.invariants {
                let value = self.eval(&invariant.expr, &row, &row_declarations, &ranges, true)?;
                domain.push(value.scalar()?.to_owned());
            }
            self.solver.query(
                &format!("line {}: table {} invariant domain", table.line, table.name),
                &row_declarations,
                &domain,
                None,
            )?;
            for transition in &table.transitions {
                let (mut vars, mut declarations, params) = self.bindings(&transition.params, "param", false)?;
                vars.extend(row.clone());
                declarations.extend(row_declarations.clone());
                let mut assumptions = domain.clone();
                assumptions.extend(params);
                for guard in &transition.requires {
                    let value = self.eval(&guard.expr, &vars, &declarations, &assumptions, true)?;
                    assumptions.push(value.scalar()?.to_owned());
                }
                self.solver.query(
                    &format!(
                        "line {}: transition {}.{} guard domain",
                        transition.line, table.name, transition.name
                    ),
                    &declarations,
                    &assumptions,
                    None,
                )?;
                let mut output = row.clone();
                for assignment in &transition.assignments {
                    let value = self.eval(&assignment.value, &vars, &declarations, &assumptions, true)?;
                    let field = table
                        .fields
                        .iter()
                        .find(|f| f.name == assignment.field)
                        .ok_or_else(|| "unknown assignment field".to_owned())?;
                    self.prove(
                        &format!(
                            "line {}: {}.{} output {} range",
                            assignment.line, table.name, transition.name, field.name
                        ),
                        &declarations,
                        &assumptions,
                        self.bound(self.ty(&field.ty)?, &value),
                    )?;
                    for (name, term) in self.record_rules(&value, &declarations, &assumptions, true)? {
                        self.prove(
                            &format!(
                                "line {}: {}.{} output {} preserves {name}",
                                assignment.line, table.name, transition.name, field.name
                            ),
                            &declarations,
                            &assumptions,
                            term,
                        )?;
                    }
                    output.insert(format!("row.{}", field.name), value);
                }
                for invariant in &table.invariants {
                    let value = self.eval(&invariant.expr, &output, &declarations, &assumptions, true)?;
                    self.prove(
                        &format!(
                            "line {}: {}.{} preserves {}",
                            invariant.line, table.name, transition.name, invariant.name
                        ),
                        &declarations,
                        &assumptions,
                        value.scalar()?.to_owned(),
                    )?;
                }
                if !transition.ensures.is_empty() {
                    let mut post_vars = vars.clone();
                    for (name, value) in output {
                        post_vars.insert(format!("after.{name}"), value);
                    }
                    for postcondition in &transition.ensures {
                        let term = self.eval(&postcondition.expr, &post_vars, &declarations, &assumptions, true)?;
                        self.prove(
                            &format!(
                                "line {}: {}.{} postcondition {}",
                                postcondition.line, table.name, transition.name, postcondition.name
                            ),
                            &declarations,
                            &assumptions,
                            term.scalar()?.to_owned(),
                        )?;
                    }
                }
            }
        }
        for transaction in &program.transactions {
            self.multi_obligations(transaction)?;
        }
        Ok(())
    }
}

// Durable effects are the same statically checked transition bodies used by
// ordinary requests. No queue descriptor can execute host callbacks or SQL.
fn check_work_effect(
    program: &Program,
    payload_type: &str,
    table_name: &str,
    effect: &str,
    line: usize,
) -> Result<(), String> {
    if payload_type != "Bool"
        && !program
            .types
            .iter()
            .any(|ty| ty.name == payload_type && matches!(ty.shape, TypeShape::Range { .. } | TypeShape::Enum(_)))
    {
        return Err(format!(
            "line {line}: work payload must have a declared nominal scalar type"
        ));
    }
    let table = program
        .tables
        .iter()
        .find(|table| table.name == table_name)
        .ok_or_else(|| format!("line {line}: unknown work target table {table_name}"))?;
    let scalar = |field: &Field| {
        field.ty == "Bool"
            || program
                .types
                .iter()
                .any(|ty| ty.name == field.ty && matches!(ty.shape, TypeShape::Range { .. } | TypeShape::Enum(_)))
    };
    if table
        .fields
        .iter()
        .chain(table.transitions.iter().flat_map(|t| t.params.iter()))
        .any(|field| !scalar(field))
    {
        return Err(format!(
            "line {line}: durable effect on typed table {table_name} requires a typed work ABI"
        ));
    }
    if table.transitions.iter().any(|transition| transition.fence.is_some()) {
        return Err(format!(
            "line {line}: work effect on fenced table {table_name} requires a coordinator lease protocol"
        ));
    }
    let transition = table
        .transitions
        .iter()
        .find(|transition| transition.name == effect)
        .ok_or_else(|| format!("line {line}: unknown work transition {table_name}.{effect}"))?;
    if transition.keyed || transition.params.len() != 1 || transition.params[0].ty != payload_type {
        return Err(format!("line {line}: work transition {table_name}.{effect} must be ordinary and accept exactly one {payload_type} parameter"));
    }
    Ok(())
}

fn migration_type<'a>(program: &'a Program, field: &Field) -> Result<&'a TypeShape, String> {
    if field.ty == "Bool" {
        return Err(format!(
            "line {}: Boolean fields cannot be used for migration conversion",
            field.line
        ));
    }
    program
        .types
        .iter()
        .find(|ty| ty.name == field.ty)
        .map(|ty| &ty.shape)
        .ok_or_else(|| format!("line {}: unknown migration type {}", field.line, field.ty))
}

fn validate_evolution(program: &Program) -> Result<(), String> {
    let mut evolved = HashSet::new();
    for evolution in &program.evolutions {
        let table = program
            .tables
            .iter()
            .find(|t| t.name == evolution.table)
            .ok_or_else(|| format!("line {}: unknown migration table {}", evolution.line, evolution.table))?;
        if !evolved.insert(&evolution.table) || evolution.previous.is_empty() {
            return Err(format!(
                "line {}: duplicate or empty migration for {}",
                evolution.line, evolution.table
            ));
        }
        let mut old_names = HashSet::new();
        for old in &evolution.previous {
            if old.name.eq_ignore_ascii_case("id") || !old_names.insert(old.name.to_ascii_lowercase()) {
                return Err(format!(
                    "line {}: duplicate or invalid old field {}",
                    old.line, old.name
                ));
            }
            if old.ty != "Bool" {
                match migration_type(program, old)? {
                    TypeShape::Range { .. } | TypeShape::Enum(_) => {}
                    _ => return Err(format!("line {}: old field must be scalar", old.line)),
                }
            }
        }
        if evolution.previous_owner != table.owner {
            return Err(format!(
                "line {}: previous and new ownership declarations must match",
                evolution.line
            ));
        }
        if let Some(owner) = &evolution.previous_owner {
            let field = evolution
                .previous
                .iter()
                .find(|field| &field.name == owner)
                .ok_or_else(|| format!("line {}: unknown previous owner field", evolution.line))?;
            if !matches!(migration_type(program, field)?, TypeShape::Range { min, .. } if *min >= 0) {
                return Err(format!(
                    "line {}: previous owner must be a nonnegative integer",
                    evolution.line
                ));
            }
        }
        if evolution.previous_tenant != table.tenant {
            return Err(format!(
                "line {}: previous and new tenant declarations must match",
                evolution.line
            ));
        }
        if let Some(tenant) = &evolution.previous_tenant {
            let field = evolution
                .previous
                .iter()
                .find(|field| &field.name == tenant)
                .ok_or_else(|| format!("line {}: unknown previous tenant field", evolution.line))?;
            if !matches!(migration_type(program, field)?, TypeShape::Range { min, .. } if *min >= 0) {
                return Err(format!(
                    "line {}: previous tenant must be a nonnegative integer",
                    evolution.line
                ));
            }
        }
        if evolution.previous_tenant.is_some()
            && evolution.previous_owner.is_none()
            && evolution.previous_policies.is_empty()
        {
            return Err(format!(
                "line {}: previous tenant-only table requires previous access policies",
                evolution.line
            ));
        }
        for policy in &evolution.previous_policies {
            if policy.role < 0 || !matches!(policy.action.as_str(), "read" | "write") {
                return Err(format!("line {}: invalid previous access policy", policy.line));
            }
            if let Some((name, value)) = &policy.attribute {
                let field = evolution
                    .previous
                    .iter()
                    .find(|field| field.name == *name)
                    .ok_or_else(|| format!("line {}: unknown previous policy attribute {name}", policy.line))?;
                if !matches!(migration_type(program, field)?, TypeShape::Range { min, max } if *min <= *value && *value <= *max)
                {
                    return Err(format!("line {}: previous policy attribute out of range", policy.line));
                }
            }
        }
        for keys in evolution.previous_uniques.iter().chain(&evolution.previous_indexes) {
            if keys.is_empty()
                || keys.iter().collect::<HashSet<_>>().len() != keys.len()
                || keys
                    .iter()
                    .any(|name| name != "id" && !old_names.contains(&name.to_ascii_lowercase()))
            {
                return Err(format!("line {}: invalid previous index key", evolution.line));
            }
        }
        for fk in &evolution.previous_foreign_keys {
            if fk.fields.len() != fk.target_fields.len()
                || fk
                    .fields
                    .iter()
                    .any(|name| name != "id" && !old_names.contains(&name.to_ascii_lowercase()))
                || !program.tables.iter().any(|other| other.name == fk.target)
            {
                return Err(format!("line {}: invalid previous foreign key", fk.line));
            }
        }
        let mut target_names = HashSet::new();
        for mapping in &evolution.mappings {
            if !target_names.insert(&mapping.target) {
                return Err(format!("line {}: duplicate target mapping", mapping.line));
            }
            let old = evolution
                .previous
                .iter()
                .find(|field| field.name == mapping.source)
                .ok_or_else(|| format!("line {}: unknown previous field {}", mapping.line, mapping.source))?;
            let new = table
                .fields
                .iter()
                .find(|field| field.name == mapping.target)
                .ok_or_else(|| format!("line {}: unknown target field {}", mapping.line, mapping.target))?;
            if old.ty == "Bool" || new.ty == "Bool" {
                if old.ty != "Bool" || new.ty != "Bool" || mapping.cases.is_some() {
                    return Err(format!(
                        "line {}: Bool migration requires unchanged Boolean mapping",
                        mapping.line
                    ));
                }
                continue;
            }
            let source = migration_type(program, old)?;
            let target = migration_type(program, new)?;
            match (&mapping.cases, source, target) {
                (None, TypeShape::Range { .. }, TypeShape::Range { .. }) => {}
                (None, TypeShape::Enum(old_cases), TypeShape::Enum(new_cases)) if old_cases == new_cases => {}
                (Some(pairs), TypeShape::Enum(old_cases), TypeShape::Enum(new_cases)) => {
                    if pairs.len() != old_cases.len()
                        || pairs
                            .iter()
                            .enumerate()
                            .any(|(i, (before, after))| before != &old_cases[i] || !new_cases.contains(after))
                    {
                        return Err(format!("line {}: enum conversion must list every old case in ordinal order and target a declared new case", mapping.line));
                    }
                }
                _ => {
                    return Err(format!(
                        "line {}: incompatible mapping requires an explicit complete enum conversion",
                        mapping.line
                    ))
                }
            }
        }
        if target_names.len() != table.fields.len() {
            return Err(format!(
                "line {}: every target field requires an explicit mapping (no default reinterpretation)",
                evolution.line
            ));
        }
        for (name, label) in [(table.owner.as_ref(), "owner"), (table.tenant.as_ref(), "tenant")] {
            if let Some(name) = name {
                let mapped = evolution
                    .mappings
                    .iter()
                    .find(|mapping| &mapping.target == name)
                    .expect("complete mapping");
                if mapped.source != *name || mapped.cases.is_some() {
                    return Err(format!(
                        "line {}: migration must preserve authenticated {label} identity",
                        evolution.line
                    ));
                }
            }
        }
    }
    let mut policies = HashSet::new();
    for policy in &program.retentions {
        let table = program
            .tables
            .iter()
            .find(|t| t.name == policy.table)
            .ok_or_else(|| format!("line {}: unknown retention table {}", policy.line, policy.table))?;
        if table.transitions.iter().any(|transition| transition.fence.is_some()) {
            return Err(format!(
                "line {}: retention on fenced table {} requires a coordinator lease protocol",
                policy.line, table.name
            ));
        }
        if !policies.insert(&policy.table) {
            return Err(format!("line {}: duplicate retention policy", policy.line));
        }
        let expires = table
            .fields
            .iter()
            .find(|field| field.name == policy.expires)
            .ok_or_else(|| format!("line {}: unknown expiry field", policy.line))?;
        let hold = table
            .fields
            .iter()
            .find(|field| field.name == policy.hold)
            .ok_or_else(|| format!("line {}: unknown hold field", policy.line))?;
        if !matches!(migration_type(program, expires)?, TypeShape::Range { min, .. } if *min >= 0)
            || hold.ty != "Bool"
            || expires.name == hold.name
        {
            return Err(format!(
                "line {}: retention requires an absolute nonnegative expiry Int and a distinct Bool hold field",
                policy.line
            ));
        }
    }
    Ok(())
}

/// Check the complete first-profile contract. Solver inputs and raw outputs are
/// retained under a unique run directory, including SAT counterexample models.
/// This trusts Z3 and this VC generator; it does not produce a kernel certificate.
fn type_acyclic(program: &Program, types: &HashMap<String, usize>, i: usize, marks: &mut [u8]) -> Result<(), String> {
    if marks[i] == 2 {
        return Ok(());
    }
    if marks[i] == 1 {
        return Err(format!(
            "line {}: recursive value type {}",
            program.types[i].line, program.types[i].name
        ));
    }
    marks[i] = 1;
    let payloads: Vec<&str> = match &program.types[i].shape {
        TypeShape::Record { fields, .. } => fields.iter().map(|f| f.ty.as_str()).collect(),
        TypeShape::Option(payload) => vec![payload],
        TypeShape::Result { ok, err } => vec![ok, err],
        TypeShape::Variant(cases) => cases.iter().filter_map(|c| c.payload.as_deref()).collect(),
        _ => vec![],
    };
    for payload in payloads {
        if payload == "Bool" {
            continue;
        }
        let index = *types
            .get(payload)
            .ok_or_else(|| format!("line {}: unknown payload type {payload}", program.types[i].line))?;
        if matches!(program.types[index].shape, TypeShape::Secret { .. }) {
            return Err(format!(
                "line {}: Secret cannot be nested in ordinary record or sum values",
                program.types[i].line
            ));
        }
        if matches!(program.types[index].shape, TypeShape::Collection { .. }) {
            return Err(format!(
                "line {}: collections cannot be nested in record or sum values without a symbolic/wire ABI",
                program.types[i].line
            ));
        }
        type_acyclic(program, types, index, marks)?;
    }
    marks[i] = 2;
    Ok(())
}

impl ResultAnalysis<'_, '_> {
    fn fresh(&mut self, state: &mut ResultFlow, path: Vec<ResultPath>) {
        let origin = self.next;
        self.next += 1;
        state.active.insert(origin);
        state.fresh.insert(origin);
        state.value.push(ResultObligation { origin, path });
    }

    fn discard(&self, state: &ResultFlow, line: usize) -> Result<(), String> {
        if state.value.iter().any(|item| {
            state.fresh.contains(&item.origin)
                && state.active.contains(&item.origin)
                && !state.handled.contains(&item.origin)
        }) {
            return Err(format!(
                "line {line}: unhandled mandatory Result produced by expression"
            ));
        }
        Ok(())
    }

    fn deliver(&self, state: &ResultFlow, delivered: &[ResultObligation], line: usize) -> Result<(), String> {
        if state
            .active
            .iter()
            .any(|origin| !state.handled.contains(origin) && !delivered.iter().any(|value| value.origin == *origin))
        {
            return Err(format!(
                "line {line}: unhandled mandatory Result parameter or produced value"
            ));
        }
        Ok(())
    }

    fn discarded(&mut self, expr: &Expr, states: Vec<ResultFlow>) -> Result<Vec<ResultFlow>, String> {
        let mut result = self.expression(expr, states)?;
        for state in &mut result {
            self.discard(state, expr.line)?;
            state.value.clear();
        }
        Ok(result)
    }

    // Contracts run in declaration order; a failed guard aborts rather than
    // delivering a value. A statically unknown predicate retains its possible
    // success path. Postconditions never discharge the caller's obligation.
    fn guards(&mut self, guards: &[NamedExpr], mut states: Vec<ResultFlow>) -> Result<Vec<ResultFlow>, String> {
        for guard in guards {
            states = self.expression(&guard.expr, states)?;
            states.retain(|state| state.truth != Some(false));
            for state in &mut states {
                self.discard(state, guard.line)?;
                state.value.clear();
                state.truth = None;
            }
        }
        Ok(states)
    }

    fn expression(&mut self, expr: &Expr, states: Vec<ResultFlow>) -> Result<Vec<ResultFlow>, String> {
        let mut result = Vec::new();
        for state in states {
            result.extend(self.one(expr, state)?);
        }
        Ok(result)
    }

    fn one(&mut self, expr: &Expr, mut state: ResultFlow) -> Result<Vec<ResultFlow>, String> {
        match &expr.kind {
            ExprKind::Var(name) => {
                state.value = state.vars.get(name).cloned().unwrap_or_default();
                state.truth = None;
                Ok(vec![state])
            }
            ExprKind::Bool(value) => {
                state.value.clear();
                state.truth = Some(*value);
                Ok(vec![state])
            }
            ExprKind::Member { value, field } => {
                // Enum.Case is a nullary constructor, not a projection.
                if matches!(&value.kind, ExprKind::Var(name)
                    if !state.vars.contains_key(name) && self.checker.types.contains_key(name))
                {
                    state.value.clear();
                    state.truth = None;
                    return Ok(vec![state]);
                }
                let mut states = self.expression(value, vec![state])?;
                for state in &mut states {
                    let previous = std::mem::take(&mut state.value);
                    state.value = previous
                        .iter()
                        .filter_map(|obligation| match obligation.path.split_first() {
                            Some((ResultPath::Field(name), suffix)) if name == field => Some(ResultObligation {
                                origin: obligation.origin,
                                path: suffix.to_vec(),
                            }),
                            _ => None,
                        })
                        .collect();
                    if previous.iter().any(|obligation| {
                        state.fresh.contains(&obligation.origin)
                            && state.active.contains(&obligation.origin)
                            && !state.handled.contains(&obligation.origin)
                            && !state
                                .value
                                .iter()
                                .any(|remaining| remaining.origin == obligation.origin)
                    }) {
                        return Err(format!(
                            "line {}: unhandled mandatory Result in discarded record field",
                            expr.line
                        ));
                    }
                    state.truth = None;
                }
                Ok(states)
            }
            ExprKind::Variant { ty, case, payload } => {
                let mut states = if let Some(payload) = payload {
                    self.expression(payload, vec![state])?
                } else {
                    vec![state]
                };
                let result_type = self.checker.ty(ty)?;
                for state in &mut states {
                    for obligation in &mut state.value {
                        obligation.path.insert(0, ResultPath::Case(case.clone()));
                    }
                    if matches!(result_type, Ty::Named(i)
                        if matches!(self.checker.program.types[i].shape, TypeShape::Result { .. }))
                    {
                        self.fresh(state, Vec::new());
                    }
                    state.truth = None;
                }
                Ok(states)
            }
            ExprKind::Record { fields, .. } => {
                let mut paths = vec![(state, Vec::<ResultObligation>::new())];
                for (name, value) in fields {
                    let mut following = Vec::new();
                    for (state, existing) in paths {
                        for mut evaluated in self.expression(value, vec![state])? {
                            let mut all = existing.clone();
                            for mut obligation in std::mem::take(&mut evaluated.value) {
                                obligation.path.insert(0, ResultPath::Field(name.clone()));
                                all.push(obligation);
                            }
                            following.push((evaluated, all));
                        }
                    }
                    paths = following;
                }
                Ok(paths
                    .into_iter()
                    .map(|(mut state, value)| {
                        state.value = value;
                        state.truth = None;
                        state
                    })
                    .collect())
            }
            ExprKind::Match { value, arms } => {
                let scrutinees = self.expression(value, vec![state])?;
                let mut outcomes = Vec::new();
                for scrutinee in scrutinees {
                    let outer_vars = scrutinee.vars.clone();
                    let before_fresh = scrutinee.fresh.clone();
                    let obligations = scrutinee.value.clone();
                    for arm in arms {
                        let mut branch = scrutinee.clone();
                        let mut payload = Vec::new();
                        for obligation in &obligations {
                            match obligation.path.split_first() {
                                None => {
                                    branch.handled.insert(obligation.origin);
                                }
                                Some((ResultPath::Case(name), rest)) if name == &arm.case => {
                                    payload.push(ResultObligation {
                                        origin: obligation.origin,
                                        path: rest.to_vec(),
                                    })
                                }
                                Some((ResultPath::Case(_), _)) => {
                                    branch.active.remove(&obligation.origin);
                                }
                                _ => unreachable!("a sum obligation is a Result or beneath its case"),
                            }
                        }
                        if let Some(binding) = &arm.binding {
                            branch.vars.insert(binding.clone(), payload.clone());
                        }
                        for mut finished in self.expression(&arm.value, vec![branch])? {
                            if finished.fresh.iter().any(|origin| {
                                (!before_fresh.contains(origin)
                                    || obligations.iter().any(|item| item.origin == *origin))
                                    && finished.active.contains(origin)
                                    && !finished.handled.contains(origin)
                                    && !finished.value.iter().any(|value| value.origin == *origin)
                            }) {
                                return Err(format!("line {}: unhandled mandatory Result in match arm", arm.line));
                            }
                            finished.vars = outer_vars.clone();
                            outcomes.push(finished);
                        }
                    }
                }
                Ok(outcomes)
            }
            ExprKind::If { condition, yes, no } => {
                let mut outcomes = Vec::new();
                for conditional in self.discarded(condition, vec![state])? {
                    if conditional.truth != Some(false) {
                        outcomes.extend(self.expression(yes, vec![conditional.clone()])?);
                    }
                    if conditional.truth != Some(true) {
                        outcomes.extend(self.expression(no, vec![conditional])?);
                    }
                }
                Ok(outcomes)
            }
            ExprKind::Call { name, args } => {
                let function = &self.checker.program.functions[self.checker.functions[name]];
                let mut paths = vec![(state, Vec::<Vec<ResultObligation>>::new())];
                for arg in args {
                    let mut next = Vec::new();
                    for (state, previous) in paths {
                        for mut evaluated in self.expression(arg, vec![state])? {
                            let mut values = previous.clone();
                            values.push(std::mem::take(&mut evaluated.value));
                            next.push((evaluated, values));
                        }
                    }
                    paths = next;
                }
                let mut outcomes = Vec::new();
                for (mut state, args) in paths {
                    let caller_vars = state.vars.clone();
                    let required: HashSet<_> = args
                        .iter()
                        .flatten()
                        .map(|value| value.origin)
                        .filter(|origin| state.active.contains(origin) && !state.handled.contains(origin))
                        .collect();
                    state.vars = function
                        .params
                        .iter()
                        .zip(args)
                        .map(|(param, value)| (param.name.clone(), value))
                        .collect();
                    for callee in self.guards(&function.requires, vec![state])? {
                        for mut result in self.expression(&function.body, vec![callee])? {
                            if required.iter().any(|origin| {
                                result.active.contains(origin)
                                    && !result.handled.contains(origin)
                                    && !result.value.iter().any(|item| item.origin == *origin)
                            }) {
                                return Err(format!(
                                    "line {}: unhandled mandatory Result in call to {name}",
                                    expr.line
                                ));
                            }
                            result.vars = caller_vars.clone();
                            outcomes.push(result);
                        }
                    }
                }
                Ok(outcomes)
            }
            ExprKind::Binary {
                op: BinaryOp::And | BinaryOp::Or,
                left,
                right,
            } => {
                let is_and = matches!(&expr.kind, ExprKind::Binary { op: BinaryOp::And, .. });
                let mut outcomes = Vec::new();
                for left_state in self.expression(left, vec![state])? {
                    self.discard(&left_state, left.line)?;
                    let truth = left_state.truth;
                    if truth != Some(is_and) {
                        let mut skipped = left_state.clone();
                        skipped.value.clear();
                        skipped.truth = Some(!is_and);
                        outcomes.push(skipped);
                    }
                    if truth != Some(!is_and) {
                        let mut evaluated = left_state;
                        evaluated.value.clear();
                        for mut right_state in self.expression(right, vec![evaluated])? {
                            self.discard(&right_state, right.line)?;
                            right_state.value.clear();
                            outcomes.push(right_state);
                        }
                    }
                }
                Ok(outcomes)
            }
            ExprKind::Binary { left, right, .. }
            | ExprKind::Multiply { left, right, .. }
            | ExprKind::Divide { left, right, .. } => {
                let states = self.discarded(left, vec![state])?;
                let mut states = self.discarded(right, states)?;
                for state in &mut states {
                    state.truth = None;
                }
                Ok(states)
            }
            ExprKind::Unary { expr: inner, op } => {
                let mut states = self.expression(inner, vec![state])?;
                for state in &mut states {
                    self.discard(state, inner.line)?;
                    state.value.clear();
                    state.truth = if *op == UnaryOp::Not {
                        state.truth.map(|truth| !truth)
                    } else {
                        None
                    };
                }
                Ok(states)
            }
            ExprKind::Convert { value, .. }
            | ExprKind::Rescale { value, .. }
            | ExprKind::Round { value, .. }
            | ExprKind::Length { value, .. } => self.discarded(value, vec![state]),
            ExprKind::Collection { items, .. } => {
                let mut states = vec![state];
                for (key, value) in items {
                    states = self.discarded(key, states)?;
                    if let Some(value) = value {
                        states = self.discarded(value, states)?;
                    }
                }
                Ok(states)
            }
            ExprKind::CollectionOp {
                source, other, args, ..
            } => {
                let mut states = self.discarded(source, vec![state])?;
                if let Some(other) = other {
                    states = self.discarded(other, states)?;
                }
                for arg in args {
                    states = self.discarded(arg, states)?;
                }
                Ok(states)
            }
            _ => {
                state.value.clear();
                state.truth = None;
                Ok(vec![state])
            }
        }
    }
}

pub fn check(program: &Program, proof_dir: &Path, typed_source: Option<&str>) -> Result<(), String> {
    let mut names = HashSet::new();
    let mut types: HashMap<String, usize> = HashMap::new();
    for (i, decl) in program.types.iter().enumerate() {
        unique(&mut names, &decl.name, "declaration").map_err(|e| format!("line {}: {e}", decl.line))?;
        match &decl.shape {
            TypeShape::Range { min, max } if min > max => {
                return Err(format!("line {}: empty range {}", decl.line, decl.name))
            }
            TypeShape::Decimal { scale, min, max } if min > max || *scale > 18 => {
                return Err(format!(
                    "line {}: invalid decimal scale or range {}",
                    decl.line, decl.name
                ))
            }
            TypeShape::BigInt { bits } if *bits == 0 || *bits > 8192 => {
                return Err(format!(
                    "line {}: bigint bit width must be 1..8192 under current resource profile",
                    decl.line
                ))
            }
            TypeShape::Text { max_bytes } | TypeShape::Bytes { max_bytes } | TypeShape::Secret { max_bytes }
                if *max_bytes > 4096 || matches!(&decl.shape, TypeShape::Secret { .. }) && *max_bytes == 0 =>
            {
                return Err(format!("line {}: byte/secret bound must be within 1..4096", decl.line))
            }
            TypeShape::Collection {
                kind,
                key,
                value,
                capacity,
            } => {
                if !(1..=4096).contains(capacity) {
                    return Err(format!("line {}: collection capacity must be 1..4096", decl.line));
                }
                if (*kind == CollectionKind::Map) != value.is_some() {
                    return Err(format!(
                        "line {}: Map needs key and value, Seq/Set one element type",
                        decl.line
                    ));
                }
                let nominal_int = |name: &str| {
                    types
                        .get(name)
                        .is_some_and(|&i| matches!(program.types[i].shape, TypeShape::Range { .. }))
                };
                let join_record = *kind == CollectionKind::Seq
                    && types.get(key).is_some_and(|&i| {
                        matches!(&program.types[i].shape, TypeShape::Record { fields, invariants }
                        if invariants.is_empty() && fields.len() == 3
                            && fields.iter().map(|f| f.name.as_str()).eq(["key", "left", "right"])
                            && fields.iter().all(|field| nominal_int(&field.ty)))
                    });
                if !(nominal_int(key) || join_record) || value.as_ref().is_some_and(|name| !nominal_int(name)) {
                    return Err(format!(
                        "line {}: collection elements need nominal bounded Int or an exact join record",
                        decl.line
                    ));
                }
            }
            TypeShape::Enum(cases) => {
                if cases.is_empty() {
                    return Err(format!("line {}: empty enum {}", decl.line, decl.name));
                }
                let mut seen = HashSet::new();
                for case in cases {
                    unique(&mut seen, case, "enum case").map_err(|e| format!("line {}: {e}", decl.line))?;
                }
            }
            TypeShape::Record { fields, invariants } => {
                if fields.is_empty() {
                    return Err(format!("line {}: empty record {}", decl.line, decl.name));
                }
                let mut seen = HashSet::new();
                for field in fields {
                    unique(&mut seen, &field.name, "record field").map_err(|e| format!("line {}: {e}", field.line))?;
                }
                let mut rules = HashSet::new();
                for rule in invariants {
                    unique(&mut rules, &rule.name, "record invariant")
                        .map_err(|e| format!("line {}: {e}", rule.line))?;
                }
            }
            TypeShape::Variant(cases) => {
                if cases.is_empty() {
                    return Err(format!("line {}: empty variant {}", decl.line, decl.name));
                }
                let mut seen = HashSet::new();
                for case in cases {
                    unique(&mut seen, &case.name, "variant case").map_err(|e| format!("line {}: {e}", case.line))?;
                }
            }
            _ => (),
        }
        types.insert(decl.name.clone(), i);
    }
    let mut marks = vec![0; program.types.len()];
    for i in 0..program.types.len() {
        type_acyclic(program, &types, i, &mut marks)?;
    }
    let mut functions = HashMap::new();
    for (i, function) in program.functions.iter().enumerate() {
        unique(&mut names, &function.name, "declaration").map_err(|e| format!("line {}: {e}", function.line))?;
        functions.insert(function.name.clone(), i);
    }
    for transaction in &program.transactions {
        unique(&mut names, &transaction.name, "declaration")
            .map_err(|error| format!("line {}: {error}", transaction.line))?;
    }
    for stream in &program.streams {
        unique(&mut names, &stream.name, "declaration").map_err(|e| format!("line {}: {e}", stream.line))?;
        if !(1..=65_536).contains(&stream.capacity) {
            return Err(format!("line {}: invalid stream buffer capacity", stream.line));
        }
        // The fixed stream protocol is affine: its sole buffer borrow has a
        // lexical release, and finish/cancel/close consume their owner once.
        let (mut state, mut borrowed) = (0u8, false); // owned, moved, closed
        for step in &stream.steps {
            match step.kind {
                StreamStepKind::Borrow if state == 0 && !borrowed => borrowed = true,
                StreamStepKind::Borrow if state == 1 => {
                    return Err(format!("line {}: use after move of stream transfer", step.line))
                }
                StreamStepKind::Borrow if state == 2 => {
                    return Err(format!("line {}: use after close of stream transfer", step.line))
                }
                StreamStepKind::Borrow => return Err(format!("line {}: overlapping stream borrow", step.line)),
                StreamStepKind::Release if borrowed => borrowed = false,
                StreamStepKind::Release => return Err(format!("line {}: release without a live borrow", step.line)),
                StreamStepKind::Move if borrowed => {
                    return Err(format!(
                        "line {}: borrow escape across stream ownership transfer",
                        step.line
                    ))
                }
                StreamStepKind::Move if state == 0 => state = 1,
                StreamStepKind::Move => {
                    return Err(format!(
                        "line {}: use after move or close of stream transfer",
                        step.line
                    ))
                }
                StreamStepKind::Finish | StreamStepKind::Cancel if state == 1 => state = 2,
                StreamStepKind::Finish | StreamStepKind::Cancel => {
                    return Err(format!("line {}: double close or worker not owned", step.line))
                }
                StreamStepKind::Close if borrowed => {
                    return Err(format!("line {}: borrow escape at resource close", step.line))
                }
                StreamStepKind::Close if state == 0 => state = 2,
                StreamStepKind::Close => return Err(format!("line {}: double close or use after move", step.line)),
            }
        }
        if state != 2 || borrowed {
            return Err(format!(
                "line {}: stream scope exits with live resource or borrow",
                stream.line
            ));
        }
    }
    for collection in &program.collections {
        unique(&mut names, &collection.name, "declaration").map_err(|e| format!("line {}: {e}", collection.line))?;
        if !(1..=4096).contains(&collection.capacity) {
            return Err(format!("line {}: invalid collection capacity", collection.line));
        }
        let element_range = |name: &str| -> Result<(i64, i64), String> {
            let index = types
                .get(name)
                .ok_or_else(|| format!("unknown collection element type {name}"))?;
            match &program.types[*index].shape {
                TypeShape::Range { min, max } => Ok((*min, *max)),
                _ => Err(format!(
                    "collection element {name} requires a nominal bounded Int; composite ABI is not yet integrated"
                )),
            }
        };
        let (key_min, key_max) =
            element_range(&collection.key).map_err(|e| format!("line {}: {e}", collection.line))?;
        let value_range = collection
            .value
            .as_ref()
            .map(|name| element_range(name))
            .transpose()
            .map_err(|e| format!("line {}: {e}", collection.line))?;
        if (collection.kind == CollectionKind::Map) != value_range.is_some() {
            return Err(format!(
                "line {}: map requires key and value; sequence/set requires one element type",
                collection.line
            ));
        }
        let expected = match collection.op {
            CollectionOp::Add if collection.kind == CollectionKind::Map => 2,
            CollectionOp::Add | CollectionOp::Remove | CollectionOp::Find | CollectionOp::Filter => 1,
            CollectionOp::SortAsc
            | CollectionOp::SortDesc
            | CollectionOp::Group
            | CollectionOp::Join
            | CollectionOp::Fold => 0,
        };
        if collection.args.len() != expected {
            return Err(format!(
                "line {}: wrong collection operation argument count: expected {expected}",
                collection.line
            ));
        }
        if matches!(
            collection.op,
            CollectionOp::SortAsc | CollectionOp::SortDesc | CollectionOp::Group
        ) && collection.kind != CollectionKind::Seq
        {
            return Err(format!("line {}: sorting/grouping requires Seq", collection.line));
        }
        if collection.op == CollectionOp::Join && collection.kind != CollectionKind::Map {
            return Err(format!("line {}: join requires Map with unique keys", collection.line));
        }
        for (i, value) in collection.args.iter().enumerate() {
            let (min, max) = if i == 1 {
                value_range.unwrap()
            } else {
                (key_min, key_max)
            };
            if *value < min || *value > max {
                return Err(format!(
                    "line {}: collection operand {i} outside nominal range",
                    collection.line
                ));
            }
        }
    }
    for coordinator in &program.coordinators {
        unique(&mut names, &coordinator.name, "declaration")
            .map_err(|error| format!("line {}: {error}", coordinator.line))?;
        if coordinator.allowed_roles.is_empty()
            || coordinator.allowed_roles.len() > 64
            || coordinator.allowed_roles.iter().any(|role| *role < 0)
        {
            return Err(format!(
                "line {}: coordinator requires 1..64 nonnegative permitted roles",
                coordinator.line
            ));
        }
        let mut roles = HashSet::new();
        for role in &coordinator.allowed_roles {
            if !roles.insert(role) {
                return Err(format!("line {}: duplicate coordinator role {role}", coordinator.line));
            }
        }
    }
    for table in &program.tables {
        let protected = table
            .transitions
            .iter()
            .find_map(|transition| transition.fence.as_deref());
        if let Some(coordinator) = protected {
            for transition in &table.transitions {
                if transition.fence.as_deref() != Some(coordinator) {
                    return Err(format!(
                        "line {}: all transitions on a fenced table must use the same coordinator",
                        transition.line
                    ));
                }
            }
        }
        for transition in &table.transitions {
            if let Some(fence) = &transition.fence {
                if !program
                    .coordinators
                    .iter()
                    .any(|coordinator| &coordinator.name == fence)
                {
                    return Err(format!("line {}: unknown coordinator {fence}", transition.line));
                }
                if table.owner.is_none() {
                    return Err(format!(
                        "line {}: fenced transition requires a table owned by a verified subject",
                        transition.line
                    ));
                }
                if table.tenant.is_none() {
                    return Err(format!(
                        "line {}: fenced transition requires a tenant-scoped table",
                        transition.line
                    ));
                }
            }
        }
    }
    let mut folded = HashSet::new();
    for table in &program.tables {
        unique(&mut names, &table.name, "declaration").map_err(|e| format!("line {}: {e}", table.line))?;
        let name = table.name.to_ascii_lowercase();
        if name.starts_with("sqlite_") {
            return Err(format!(
                "line {}: reserved SQLite namespace: {}",
                table.line, table.name
            ));
        }
        if name == "ral" || name.starts_with("ral_internal_") {
            return Err(format!(
                "line {}: reserved RAL internal table: {}",
                table.line, table.name
            ));
        }
        if !folded.insert(name) {
            return Err(format!(
                "line {}: SQLite table case collision: {}",
                table.line, table.name
            ));
        }
    }
    for queue in &program.queues {
        unique(&mut names, &queue.name, "declaration").map_err(|e| format!("line {}: {e}", queue.line))?;
        if queue.name.len() > 80 {
            return Err(format!("line {}: work name exceeds 80 UTF-8 bytes", queue.line));
        }
        if !folded.insert(queue.name.to_ascii_lowercase()) {
            return Err(format!(
                "line {}: durable work name collides case-insensitively with a table or work declaration",
                queue.line
            ));
        }
        if queue.version <= 0 || queue.attempts <= 0 {
            return Err(format!(
                "line {}: queue version and attempts must be positive",
                queue.line
            ));
        }
        check_work_effect(program, &queue.message, &queue.table, &queue.effect, queue.line)?;
    }
    for job in &program.jobs {
        unique(&mut names, &job.name, "declaration").map_err(|e| format!("line {}: {e}", job.line))?;
        if job.name.len() > 80 {
            return Err(format!("line {}: work name exceeds 80 UTF-8 bytes", job.line));
        }
        if !folded.insert(job.name.to_ascii_lowercase()) {
            return Err(format!(
                "line {}: durable work name collides case-insensitively with a table or work declaration",
                job.line
            ));
        }
        if job.attempts <= 0 || job.period_ms.is_some_and(|period| period <= 0) {
            return Err(format!(
                "line {}: job attempts and optional period_ms must be positive",
                job.line
            ));
        }
        if job.period_ms.is_some() && job.compensate.is_some() {
            return Err(format!(
                "line {}: periodic job cycles cannot use one-shot compensation",
                job.line
            ));
        }
        check_work_effect(program, &job.checkpoint, &job.table, &job.effect, job.line)?;
        if let Some(compensation) = &job.compensate {
            check_work_effect(program, &job.checkpoint, &job.table, compensation, job.line)?;
        }
    }
    for store in &program.stores {
        unique(&mut names, &store.name, "declaration").map_err(|e| format!("line {}: {e}", store.line))?;
        if store.max_bytes <= 0 || store.max_bytes > 65536 || store.quota_bytes < store.max_bytes {
            return Err(format!(
                "line {}: object_store requires 1..65536 max bytes and quota >= max bytes",
                store.line
            ));
        }
        for (action, roles) in [("read", &store.read_roles), ("write", &store.write_roles)] {
            let mut distinct = HashSet::new();
            if roles.is_empty() || roles.iter().any(|role| *role < 0 || !distinct.insert(*role)) {
                return Err(format!(
                    "line {}: object_store requires distinct explicit nonnegative {action} permit roles",
                    store.line
                ));
            }
        }
        if !folded.insert(store.name.to_ascii_lowercase()) {
            return Err(format!(
                "line {}: SQLite name case collision: {}",
                store.line, store.name
            ));
        }
    }
    for client in &program.clients {
        unique(&mut names, &client.name, "declaration").map_err(|e| format!("line {}: {e}", client.line))?;
        let mut roles = HashSet::new();
        if client.allowed_roles.is_empty()
            || client
                .allowed_roles
                .iter()
                .any(|role| *role < 0 || !roles.insert(*role))
        {
            return Err(format!(
                "line {}: client requires distinct explicit nonnegative permit roles",
                client.line
            ));
        }
        if client.timeout_ms == 0
            || client.timeout_ms > 30_000
            || client.port == 0
            || client.host.len() > 253
            || client.host.is_empty()
            || client
                .host
                .split('.')
                .any(|label| label.is_empty() || label.starts_with('-') || label.ends_with('-'))
            || client.path.len() > 1024
            || client.path.starts_with("//")
            || client
                .readiness_path
                .as_ref()
                .is_some_and(|path| path.len() > 1024 || path.starts_with("//"))
        {
            return Err(format!(
                "line {}: invalid fixed client destination or timeout",
                client.line
            ));
        }
    }
    for route in &program.routes {
        unique(&mut names, &route.name, "declaration").map_err(|e| format!("line {}: {e}", route.line))?;
        let version_prefix = format!("v{}", route.version);
        if program.tables.iter().any(|table| table.name == version_prefix) {
            return Err(format!(
                "line {}: versioned route collides with legacy table {}",
                route.line, version_prefix
            ));
        }
    }
    for entry in &program.crypto {
        unique(&mut names, &entry.name, "declaration").map_err(|e| format!("line {}: {e}", entry.line))?;
    }
    crate::crypto::check(program)?;
    let mut checker = Checker {
        program,
        types,
        functions,
        solver: Solver::new(proof_dir, program)?,
    };
    checker.validate()?;
    validate_evolution(program)?;
    checker.solver.evidence = typed_source
        .map(|text| evidence::Evidence::new(program, text))
        .transpose()?;
    checker.obligations()?;
    if let Some(export) = checker.solver.evidence {
        export.publish(proof_dir)?;
    } else {
        // Record polarity at construction, not from Z3's answer or the last assertion.
        let index = serde_json::json!({
            "schema": "ral.obligations.v1",
            "count": checker.solver.next,
            "domains": checker.solver.domains,
        });
        fs::write(proof_dir.join("obligations.json"), index.to_string()).map_err(|e| e.to_string())?;
    }
    Ok(())
}

#[cfg(test)]
mod tests;
