//! Program-specific bridge for acyclic Bool/i64/closed-enum expressions and calls.
//! Parsed source and emitted Rust functions/callbacks are decoded independently;
//! the full-unit structural validator rejects every unsupported declaration/byte.
//! The Lean result relates these decoded operational models, not native Rust or
//! SQLite; nominal source typing, Z3, rustc and runtime remain trusted boundaries.
use crate::ast::*;
use std::collections::BTreeMap;
use std::fmt::Write;

type Slots = BTreeMap<String, (usize, bool)>;
type Signature = (Vec<bool>, bool);

#[derive(Debug, PartialEq, Eq)]
enum ScalarExpr {
    Int(i64),
    Bool(bool),
    Slot(usize, bool),
    Neg(Box<Self>),
    Not(Box<Self>),
    Binary(BinaryOp, Box<Self>, Box<Self>),
    If(Box<Self>, Box<Self>, Box<Self>),
    EnumCase(usize),
    EnumMatch(usize, Box<Self>, Vec<(usize, Self)>),
    Call(usize, Vec<Self>),
    Contract(Vec<(String, Self)>, Box<Self>, Vec<(String, Self)>),
}

fn source(
    expr: &Expr,
    slots: &Slots,
    functions: &BTreeMap<String, usize>,
    enums: &BTreeMap<String, Vec<String>>,
) -> Result<ScalarExpr, String> {
    Ok(match &expr.kind {
        ExprKind::Int(n) => ScalarExpr::Int(*n),
        ExprKind::Bool(b) => ScalarExpr::Bool(*b),
        ExprKind::Var(name) => {
            let (index, boolean) = slots.get(name).ok_or_else(|| format!("unbound source slot {name}"))?;
            ScalarExpr::Slot(*index, *boolean)
        }
        ExprKind::Unary { op, expr } => match op {
            UnaryOp::Neg => ScalarExpr::Neg(Box::new(source(expr, slots, functions, enums)?)),
            UnaryOp::Not => ScalarExpr::Not(Box::new(source(expr, slots, functions, enums)?)),
        },
        ExprKind::Binary { op, left, right } => ScalarExpr::Binary(
            *op,
            Box::new(source(left, slots, functions, enums)?),
            Box::new(source(right, slots, functions, enums)?),
        ),
        ExprKind::If { condition, yes, no } => ScalarExpr::If(
            Box::new(source(condition, slots, functions, enums)?),
            Box::new(source(yes, slots, functions, enums)?),
            Box::new(source(no, slots, functions, enums)?),
        ),
        ExprKind::Call { name, args } => ScalarExpr::Call(
            *functions
                .get(name)
                .ok_or_else(|| format!("unknown scalar function {name}"))?,
            args.iter()
                .map(|arg| source(arg, slots, functions, enums))
                .collect::<Result<_, _>>()?,
        ),
        ExprKind::Variant {
            ty,
            case,
            payload: None,
        } => ScalarExpr::EnumCase(
            enums
                .get(ty)
                .ok_or("non-enum source constructor")?
                .iter()
                .position(|name| name == case)
                .ok_or("unknown source enum case")?,
        ),
        ExprKind::Member { value, field } => {
            let ExprKind::Var(ty) = &value.kind else {
                return Err("non-enum source member".into());
            };
            ScalarExpr::EnumCase(
                enums
                    .get(ty)
                    .ok_or("non-enum source constructor")?
                    .iter()
                    .position(|name| name == field)
                    .ok_or("unknown source enum case")?,
            )
        }
        ExprKind::Match { value, arms } => {
            let ty = &arms.first().ok_or("empty source enum match")?.ty;
            let cases = enums.get(ty).ok_or("source match must be an enum")?;
            if arms.len() != cases.len() {
                return Err("source enum match is not exhaustive".into());
            }
            let mut seen = vec![false; cases.len()];
            let mut selected = Vec::with_capacity(arms.len());
            for arm in arms {
                if arm.ty != *ty || arm.binding.is_some() {
                    return Err("invalid source enum arm".into());
                }
                let ordinal = cases
                    .iter()
                    .position(|case| case == &arm.case)
                    .ok_or("unknown source match case")?;
                if seen[ordinal] {
                    return Err("duplicate source enum arm".into());
                }
                seen[ordinal] = true;
                selected.push((ordinal, source(&arm.value, slots, functions, enums)?));
            }
            ScalarExpr::EnumMatch(cases.len(), Box::new(source(value, slots, functions, enums)?), selected)
        }
        _ => return Err("scalar certificate requires Bool/i64/closed-enum expressions".into()),
    })
}

fn acyclic(expr: &ScalarExpr, bodies: &[ScalarExpr], marks: &mut [u8]) -> Result<(), String> {
    match expr {
        ScalarExpr::Call(index, args) => {
            for arg in args {
                acyclic(arg, bodies, marks)?;
            }
            match marks
                .get(*index)
                .copied()
                .ok_or("scalar call index outside function table")?
            {
                1 => return Err("recursive scalar function cannot be certified".into()),
                2 => (),
                _ => {
                    marks[*index] = 1;
                    acyclic(&bodies[*index], bodies, marks)?;
                    marks[*index] = 2;
                }
            }
        }
        ScalarExpr::Binary(_, left, right) => {
            acyclic(left, bodies, marks)?;
            acyclic(right, bodies, marks)?;
        }
        ScalarExpr::If(condition, yes, no) => {
            acyclic(condition, bodies, marks)?;
            acyclic(yes, bodies, marks)?;
            acyclic(no, bodies, marks)?;
        }
        ScalarExpr::EnumMatch(_, scrutinee, arms) => {
            acyclic(scrutinee, bodies, marks)?;
            for (_, branch) in arms {
                acyclic(branch, bodies, marks)?;
            }
        }
        ScalarExpr::Contract(pre, body, post) => {
            for (_, e) in pre {
                acyclic(e, bodies, marks)?;
            }
            acyclic(body, bodies, marks)?;
            for (_, e) in post {
                acyclic(e, bodies, marks)?;
            }
        }
        ScalarExpr::Neg(inner) | ScalarExpr::Not(inner) => acyclic(inner, bodies, marks)?,
        ScalarExpr::Int(_) | ScalarExpr::Bool(_) | ScalarExpr::Slot(_, _) | ScalarExpr::EnumCase(_) => (),
    }
    Ok(())
}
// Prefix parser for precisely the Rust expression grammar emitted by codegen.
// The entire compilation unit is independently compared by validate(), so a
// non-expression token, metadata mutation, missing declaration or extra item
// cannot be hidden by skipping it here.
struct Cursor<'a> {
    rest: &'a str,
    types: &'a [bool],
    row_len: usize,
    functions: &'a [Signature],
    function_body: bool,
}
impl<'a> Cursor<'a> {
    fn take(&mut self, prefix: &str) -> Result<(), String> {
        self.rest = self.rest.strip_prefix(prefix).ok_or_else(|| {
            format!(
                "expected {prefix:?} in emitted scalar Rust near {:?}",
                self.rest.chars().take(48).collect::<String>()
            )
        })?;
        Ok(())
    }
    fn index(&mut self, prefix: &str) -> Result<ScalarExpr, String> {
        self.take(prefix)?;
        let end = if prefix == "a" {
            self.rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(self.rest.len())
        } else {
            self.rest.find(']').ok_or("unterminated Rust slot")?
        };
        let index: usize = self.rest[..end].parse().map_err(|_| "invalid Rust slot index")?;
        self.rest = &self.rest[end..];
        if prefix != "a" {
            self.take("]")?;
        }
        let absolute = if prefix == "args[" {
            self.row_len.checked_add(index).ok_or("slot overflow")?
        } else {
            index
        };
        let boolean = *self
            .types
            .get(absolute)
            .ok_or("Rust slot outside declared environment")?;
        Ok(ScalarExpr::Slot(absolute, boolean))
    }
    fn call(&mut self) -> Result<ScalarExpr, String> {
        self.take("f")?;
        let end = self.rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(self.rest.len());
        let index: usize = self.rest[..end].parse().map_err(|_| "invalid Rust function number")?;
        let arity = self
            .functions
            .get(index)
            .ok_or("unknown emitted Rust function")?
            .0
            .len();
        self.rest = &self.rest[end..];
        self.take("(")?;
        let mut args = Vec::with_capacity(arity);
        for i in 0..arity {
            if i != 0 {
                self.take(", ")?;
            }
            let boolean = self.functions[index].0[i];
            if boolean {
                self.take("((")?;
            }
            let arg = self.expr()?;
            if boolean {
                self.take(") as i64)")?;
            }
            args.push(arg);
        }
        self.take(")")?;
        Ok(ScalarExpr::Call(index, args))
    }
    fn expr(&mut self) -> Result<ScalarExpr, String> {
        if self.rest.starts_with("std::ops::") {
            self.take("std::ops::")?;
            let (name, tail) = self.rest.split_once("::").ok_or("unknown Rust operation")?;
            self.rest = tail;
            if name == "Neg" {
                self.take("neg(")?;
                let inner = self.expr()?;
                self.take(")")?;
                return Ok(ScalarExpr::Neg(Box::new(inner)));
            }
            let op = match name {
                "Add" => BinaryOp::Add,
                "Sub" => BinaryOp::Sub,
                "Mul" => BinaryOp::Mul,
                _ => return Err("unsupported Rust operation".into()),
            };
            self.take(match name {
                "Add" => "add(",
                "Sub" => "sub(",
                _ => "mul(",
            })?;
            let left = self.expr()?;
            self.take(", ")?;
            let right = self.expr()?;
            self.take(")")?;
            return Ok(ScalarExpr::Binary(op, Box::new(left), Box::new(right)));
        }
        if self.function_body && self.rest.starts_with("result") {
            self.take("result")?;
            let index = self.types.len().checked_sub(1).ok_or("missing function result slot")?;
            return Ok(ScalarExpr::Slot(index, self.types[index]));
        }
        if self.function_body && self.rest.starts_with('a') {
            return self.index("a");
        }
        if self.rest.starts_with('f') && self.rest.as_bytes().get(1).is_some_and(u8::is_ascii_digit) {
            return self.call();
        }
        if self.rest.starts_with("row[") && !self.function_body {
            return self.index("row[");
        }
        if self.rest.starts_with("args[") && !self.function_body {
            return self.index("args[");
        }
        if self.rest.starts_with("true") {
            self.take("true")?;
            return Ok(ScalarExpr::Bool(true));
        }
        if self.rest.starts_with("false") {
            self.take("false")?;
            return Ok(ScalarExpr::Bool(false));
        }
        if self.rest.as_bytes().first().is_some_and(u8::is_ascii_digit) {
            let end = self.rest.find("i64").ok_or("invalid emitted enum constructor")?;
            if end == 0 || !self.rest[..end].bytes().all(|b| b.is_ascii_digit()) {
                return Err("invalid emitted enum constructor".into());
            }
            let ordinal = self.rest[..end].parse().map_err(|_| "enum constructor out of range")?;
            self.rest = &self.rest[end + 3..];
            return Ok(ScalarExpr::EnumCase(ordinal));
        }
        self.take("(")?;
        if self.rest.starts_with("match ") {
            self.take("match ")?;
            let scrutinee = self.expr()?;
            self.take(" {")?;
            let mut arms = Vec::new();
            while !self
                .rest
                .starts_with(" _ => unreachable!(\"validated exhaustive match\"), })")
            {
                self.take(" ")?;
                let end = self.rest.find("i64 => ").ok_or("invalid emitted enum arm ordinal")?;
                if end == 0 || !self.rest[..end].bytes().all(|b| b.is_ascii_digit()) {
                    return Err("invalid emitted enum discriminant".into());
                }
                let ordinal = self.rest[..end].parse().map_err(|_| "enum discriminant out of range")?;
                self.rest = &self.rest[end..];
                self.take("i64 => ")?;
                let body = self.expr()?;
                self.take(",")?;
                arms.push((ordinal, body));
            }
            self.take(" _ => unreachable!(\"validated exhaustive match\"), })")?;
            return Ok(ScalarExpr::EnumMatch(arms.len(), Box::new(scrutinee), arms));
        }
        if self.rest.starts_with("if ") {
            self.take("if ")?;
            let condition = self.expr()?;
            self.take(" { ")?;
            let yes = self.expr()?;
            self.take(" } else { ")?;
            let no = self.expr()?;
            self.take(" })")?;
            return Ok(ScalarExpr::If(Box::new(condition), Box::new(yes), Box::new(no)));
        }
        if self.rest.starts_with('!') {
            self.take("!")?;
            let inner = self.expr()?;
            self.take(")")?;
            return Ok(ScalarExpr::Not(Box::new(inner)));
        }
        // Native literals always carry i64; unparenthesized or suffixed
        // reinterpretations are not admitted by this decoder.
        if let Some(end) = self.rest.find("i64)") {
            let number = &self.rest[..end];
            if !number.is_empty()
                && number
                    .chars()
                    .enumerate()
                    .all(|(i, c)| c.is_ascii_digit() || i == 0 && c == '-')
            {
                let n = number.parse().map_err(|_| "Rust i64 literal out of range")?;
                self.rest = &self.rest[end + 4..];
                return Ok(ScalarExpr::Int(n));
            }
        }
        let left = self.expr()?;
        if self.rest.starts_with(" != 0)") {
            self.take(" != 0)")?;
            let boolean = match &left {
                ScalarExpr::Slot(_, boolean) => *boolean,
                ScalarExpr::Call(index, _) => self.functions[*index].1,
                _ => false,
            };
            if !boolean {
                return Err("Rust boolean decode on non-Boolean expression".into());
            }
            return Ok(left);
        }
        let (op, text) = [
            (BinaryOp::Le, " <= "),
            (BinaryOp::Ge, " >= "),
            (BinaryOp::Eq, " == "),
            (BinaryOp::Ne, " != "),
            (BinaryOp::And, " && "),
            (BinaryOp::Or, " || "),
            (BinaryOp::Lt, " < "),
            (BinaryOp::Gt, " > "),
        ]
        .into_iter()
        .find(|(_, text)| self.rest.starts_with(*text))
        .ok_or("unsupported emitted Rust binary operator")?;
        self.take(text)?;
        let right = self.expr()?;
        self.take(")")?;
        Ok(ScalarExpr::Binary(op, Box::new(left), Box::new(right)))
    }
}

fn target(
    text: &str,
    types: &[bool],
    row_len: usize,
    result_boolean: bool,
    functions: &[Signature],
    function_body: bool,
) -> Result<ScalarExpr, String> {
    let inner = if result_boolean {
        text.strip_prefix("((")
            .and_then(|s| s.strip_suffix(") as i64)"))
            .ok_or("missing Boolean-to-i64 assignment encoding")?
    } else {
        text
    };
    let mut cursor = Cursor {
        rest: inner,
        types,
        row_len,
        functions,
        function_body,
    };
    let expr = cursor.expr()?;
    if !cursor.rest.is_empty() {
        return Err(format!("trailing Rust expression syntax: {:?}", cursor.rest));
    }
    Ok(expr)
}

fn op(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Add => "add",
        BinaryOp::Sub => "sub",
        BinaryOp::Mul => "mul",
        BinaryOp::Lt => "lt",
        BinaryOp::Le => "le",
        BinaryOp::Gt => "gt",
        BinaryOp::Ge => "ge",
        BinaryOp::Eq => "eq",
        BinaryOp::Ne => "ne",
        BinaryOp::And => "and",
        BinaryOp::Or => "or",
    }
}
fn lean(expr: &ScalarExpr, target: bool) -> String {
    let tag = if target {
        "ScalarLowering.RustExpr"
    } else {
        "ScalarLowering.SourceExpr"
    };
    match expr {
        ScalarExpr::Int(n) => format!("({tag}.int ({n} : Int))"),
        ScalarExpr::Bool(b) => format!("({tag}.bool {b})"),
        ScalarExpr::EnumCase(ordinal) => format!("({tag}.enumCase {ordinal})"),
        ScalarExpr::EnumMatch(size, scrutinee, arms) => format!(
            "({tag}.enumMatch {size} {} [{}])",
            lean(scrutinee, target),
            arms.iter()
                .map(|(n, e)| format!("({n}, {})", lean(e, target)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ScalarExpr::Slot(i, b) => format!("({tag}.slot {i} {b})"),
        ScalarExpr::Neg(e) => format!("({tag}.neg {})", lean(e, target)),
        ScalarExpr::Not(e) => format!("({tag}.not {})", lean(e, target)),
        ScalarExpr::Binary(o, a, b) => {
            let ctor = if target {
                match o {
                    BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => "arithmetic",
                    BinaryOp::And | BinaryOp::Or => "shortCircuit",
                    _ => "comparison",
                }
            } else {
                "binary"
            };
            format!("({tag}.{ctor} .{} {} {})", op(*o), lean(a, target), lean(b, target))
        }
        ScalarExpr::If(c, y, n) => format!(
            "({tag}.ite {} {} {})",
            lean(c, target),
            lean(y, target),
            lean(n, target)
        ),
        ScalarExpr::Call(i, args) => format!(
            "({tag}.call {i} [{}])",
            args.iter().map(|arg| lean(arg, target)).collect::<Vec<_>>().join(", ")
        ),
        ScalarExpr::Contract(pre, body, post) => format!(
            "({tag}.contract [{}] {} [{}])",
            pre.iter()
                .map(|(name, e)| format!(
                    "({}, {})",
                    lean_string(name).expect("validated contract label"),
                    lean(e, target)
                ))
                .collect::<Vec<_>>()
                .join(", "),
            lean(body, target),
            post.iter()
                .map(|(name, e)| format!(
                    "({}, {})",
                    lean_string(name).expect("validated contract label"),
                    lean(e, target)
                ))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}
fn lean_string(name: &str) -> Result<String, String> {
    if !name.is_ascii() || name.bytes().any(|b| b < 32 || b == 127) {
        return Err("scalar certificate requires ASCII printable guard names".into());
    }
    Ok(format!("{name:?}"))
}
fn extract<'a>(line: &'a str, prefix: &str, suffix: &str) -> Result<&'a str, String> {
    line.strip_prefix(prefix)
        .and_then(|s| s.strip_suffix(suffix))
        .ok_or_else(|| format!("unexpected Rust scalar callback line: {line:?}"))
}

/// This Rust item carries the *entire* original RAL document in the compiled
/// unit. Even declarations unused by runtime descriptors have target coverage.
/// The trusted Rust string printer and parser are not proved by the Lean model.
pub fn attach_source(generated: &str, source_text: &str) -> String {
    format!("{generated}const _RAL_CERTIFIED_SOURCE: &str = {source_text:?};\n")
}
fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut result = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        result.push(DIGITS[(byte >> 4) as usize] as char);
        result.push(DIGITS[(byte & 15) as usize] as char);
    }
    result
}

/// Returns the closed Lean program-specific certificate. Validation must use
/// the same generated bytes subsequently passed to rustc.
pub fn reify(program: &Program, source_text: &str, generated: &str) -> Result<String, String> {
    let suffix = format!("const _RAL_CERTIFIED_SOURCE: &str = {source_text:?};\n");
    let base = generated
        .strip_suffix(&suffix)
        .ok_or("emitted artifact lacks complete original RAL source declaration")?;
    super::lowering_validation::validate(program, base)?;
    let functions: BTreeMap<String, usize> = program
        .functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.clone(), i))
        .collect();
    let enums: BTreeMap<String, Vec<String>> = program
        .types
        .iter()
        .filter_map(|ty| {
            if let TypeShape::Enum(cases) = &ty.shape {
                Some((ty.name.clone(), cases.clone()))
            } else {
                None
            }
        })
        .collect();
    let signatures: Vec<Signature> = program
        .functions
        .iter()
        .map(|f| (f.params.iter().map(|p| p.ty == "Bool").collect(), f.result == "Bool"))
        .collect();
    let mut source_functions = Vec::new();
    let mut target_functions = Vec::new();
    let mut bodies = Vec::new();
    for (i, function) in program.functions.iter().enumerate() {
        let mut slots = Slots::new();
        for (p, param) in function.params.iter().enumerate() {
            slots.insert(param.name.clone(), (p, param.ty == "Bool"));
        }
        let params = (0..function.params.len())
            .map(|p| format!("a{p}: i64"))
            .collect::<Vec<_>>()
            .join(", ");
        let has_contract = !function.requires.is_empty() || !function.ensures.is_empty();
        let (expected, actual) = if has_contract {
            let header = format!("fn f{i}({params}) -> i64 {{\n");
            let start = generated
                .find(&header)
                .ok_or("emitted contracted scalar function missing")?
                + header.len();
            let end = generated[start..]
                .find("  result\n}\n")
                .ok_or("emitted scalar function missing result")?
                + start;
            let mut lines = generated[start..end].lines();
            let mut source_pre = Vec::new();
            let mut target_pre = Vec::new();
            for requirement in &function.requires {
                let line = lines.next().ok_or("missing emitted pure function precondition")?;
                let (rendered, label) = line
                    .strip_prefix("  if !(")
                    .and_then(|s| s.rsplit_once(") { panic!("))
                    .ok_or("malformed pure function precondition")?;
                let expected_label = format!(
                    "pure function {} precondition {} failed",
                    function.name, requirement.name
                );
                if extract(label, "", "); }")? != lean_string(&expected_label)? {
                    return Err("emitted pure function precondition label differs".into());
                }
                source_pre.push((
                    expected_label.clone(),
                    source(&requirement.expr, &slots, &functions, &enums)?,
                ));
                target_pre.push((
                    expected_label,
                    target(rendered, &signatures[i].0, 0, false, &signatures, true)?,
                ));
            }
            let rendered = extract(
                lines.next().ok_or("missing pure function result")?,
                "  let result: i64 = ",
                ";",
            )?;
            let source_body = source(&function.body, &slots, &functions, &enums)?;
            let target_body = target(rendered, &signatures[i].0, 0, signatures[i].1, &signatures, true)?;
            slots.insert("result".to_owned(), (function.params.len(), signatures[i].1));
            let mut post_types = signatures[i].0.clone();
            post_types.push(signatures[i].1);
            let mut source_post = Vec::new();
            let mut target_post = Vec::new();
            for postcondition in &function.ensures {
                let line = lines.next().ok_or("missing emitted pure function postcondition")?;
                let (rendered, label) = line
                    .strip_prefix("  if !(")
                    .and_then(|s| s.rsplit_once(") { panic!("))
                    .ok_or("malformed pure function postcondition")?;
                let expected_label = format!(
                    "pure function {} postcondition {} failed",
                    function.name, postcondition.name
                );
                if extract(label, "", "); }")? != lean_string(&expected_label)? {
                    return Err("emitted pure function postcondition label differs".into());
                }
                source_post.push((
                    expected_label.clone(),
                    source(&postcondition.expr, &slots, &functions, &enums)?,
                ));
                target_post.push((
                    expected_label,
                    target(rendered, &post_types, 0, false, &signatures, true)?,
                ));
            }
            if lines.next().is_some() {
                return Err("extra emitted pure function statement".into());
            }
            (
                ScalarExpr::Contract(source_pre, Box::new(source_body), source_post),
                ScalarExpr::Contract(target_pre, Box::new(target_body), target_post),
            )
        } else {
            let header = format!("fn f{i}({params}) -> i64 {{ ");
            let rendered = generated
                .lines()
                .find_map(|s| s.strip_prefix(&header).and_then(|s| s.strip_suffix(" }")))
                .ok_or("emitted scalar function missing")?;
            (
                source(&function.body, &slots, &functions, &enums)?,
                target(rendered, &signatures[i].0, 0, signatures[i].1, &signatures, true)?,
            )
        };
        source_functions.push(format!("({}, {})", function.params.len(), lean(&expected, false)));
        target_functions.push(format!("({}, {})", function.params.len(), lean(&actual, true)));
        bodies.push(expected);
    }
    let mut marks = vec![0; bodies.len()];
    for body in &bodies {
        acyclic(body, &bodies, &mut marks)?;
    }
    let mut source_actions = Vec::new();
    let mut target_actions = Vec::new();
    let mut source_rules = Vec::new();
    let mut target_rules = Vec::new();
    for (ti, table) in program.tables.iter().enumerate() {
        let row_len = table.fields.len();
        let mut row_slots = Slots::new();
        let row_types: Vec<bool> = table.fields.iter().map(|f| f.ty == "Bool").collect();
        for (i, field) in table.fields.iter().enumerate() {
            row_slots.insert(format!("row.{}", field.name), (i, row_types[i]));
        }
        for (ri, rule) in table.invariants.iter().enumerate() {
            let line = format!("fn rule_{ti}_{ri}(row: &[i64]) -> bool {{ ");
            let rendered = generated
                .lines()
                .find_map(|s| s.strip_prefix(&line).and_then(|s| s.strip_suffix(" }")))
                .ok_or("emitted invariant rule missing")?;
            let actual = target(rendered, &row_types, row_len, false, &signatures, false)?;
            let expected = source(&rule.expr, &row_slots, &functions, &enums)?;
            source_rules.push(lean(&expected, false));
            target_rules.push(lean(&actual, true));
        }
        for (ai, action) in table.transitions.iter().enumerate() {
            let mut slots = row_slots.clone();
            let mut types = row_types.clone();
            for (i, param) in action.params.iter().enumerate() {
                let boolean = param.ty == "Bool";
                slots.insert(param.name.clone(), (row_len + i, boolean));
                types.push(boolean);
            }
            let header = format!(
                "fn action_{ti}_{ai}(row: &[i64], args: &[i64], out: &mut [i64]) -> Result<(), &'static str> {{\n"
            );
            let start = generated.find(&header).ok_or("emitted action callback missing")? + header.len();
            let end = generated[start..]
                .find("  Ok(())\n}\n")
                .ok_or("emitted callback missing terminator")?
                + start;
            let mut lines = generated[start..end].lines();
            let mut sg = Vec::new();
            let mut tg = Vec::new();
            for guard in &action.requires {
                let line = lines.next().ok_or("missing emitted guard")?;
                let (body, label) = line
                    .strip_prefix("  if !(")
                    .and_then(|s| s.rsplit_once(") { return Err("))
                    .ok_or("malformed emitted guard")?;
                let label = extract(label, "", "); }")?;
                if label != lean_string(&guard.name)? {
                    return Err("emitted guard name differs from source".into());
                }
                sg.push(format!(
                    "({}, {})",
                    lean_string(&guard.name)?,
                    lean(&source(&guard.expr, &slots, &functions, &enums)?, false)
                ));
                tg.push(format!(
                    "({}, {})",
                    lean_string(&guard.name)?,
                    lean(&target(body, &types, row_len, false, &signatures, false)?, true)
                ));
            }
            let mut su = Vec::new();
            let mut tu = Vec::new();
            for (i, field) in table.fields.iter().enumerate() {
                let line = lines.next().ok_or("missing emitted assignment")?;
                let rendered = extract(line, &format!("  let next_{i}: i64 = "), ";")?;
                match action
                    .assignments
                    .iter()
                    .find(|assignment| assignment.field == field.name)
                {
                    Some(assignment) => {
                        let expected = source(&assignment.value, &slots, &functions, &enums)?;
                        let actual = target(rendered, &types, row_len, row_types[i], &signatures, false)?;
                        su.push(format!("some {}", lean(&expected, false)));
                        tu.push(format!("some {}", lean(&actual, true)));
                    }
                    None => {
                        if rendered != format!("row[{i}]") {
                            return Err("unchanged field does not copy old row".into());
                        }
                        su.push("none".to_owned());
                        tu.push("none".to_owned());
                    }
                }
            }
            for i in 0..row_len {
                let line = lines.next().ok_or("missing emitted output write")?;
                if line != format!("  out[{i}] = next_{i};") {
                    return Err("emitted output write differs from declaration".into());
                }
            }
            if lines.next().is_some() {
                return Err("extra statement in emitted callback".into());
            }
            source_actions.push(format!("([{}], [{}])", sg.join(", "), su.join(", ")));
            target_actions.push(format!("([{}], [{}])", tg.join(", "), tu.join(", ")));
        }
    }
    let mut proof = format!("import ScalarLowering\n-- RAL_SOURCE_BYTES_HEX {}\n-- RAL_TARGET_BYTES_HEX {}\n\n/- Program-specific reification of parsed RAL and independently decoded emitted Rust.\n   Full-unit coverage is checked by the structural validator before this file is emitted. -/\nnamespace ScalarCertificate\nopen ScalarLowering\n", hex(source_text.as_bytes()), hex(generated.as_bytes()));
    writeln!(
        proof,
        "def sourceFunctions : List (Nat × SourceExpr) := [{}]",
        source_functions.join(", ")
    )
    .unwrap();
    writeln!(
        proof,
        "def targetFunctions : List (Nat × RustExpr) := [{}]",
        target_functions.join(", ")
    )
    .unwrap();
    writeln!(
        proof,
        "def sourceActions : List (List (String × SourceExpr) × List (Option SourceExpr)) := [{}]",
        source_actions.join(", ")
    )
    .unwrap();
    writeln!(
        proof,
        "def targetActions : List (List (String × RustExpr) × List (Option RustExpr)) := [{}]",
        target_actions.join(", ")
    )
    .unwrap();
    writeln!(
        proof,
        "def sourceRules : List SourceExpr := [{}]",
        source_rules.join(", ")
    )
    .unwrap();
    writeln!(
        proof,
        "def targetRules : List RustExpr := [{}]",
        target_rules.join(", ")
    )
    .unwrap();
    proof.push_str(
        r#"
theorem functions_reify :
    targetFunctions = sourceFunctions.map (fun (n, body) => (n, lower body)) := by
  simp [sourceFunctions, targetFunctions, lower]
theorem actions_reify :
    targetActions = sourceActions.map
      (fun (g, u) => (g.map (fun (n, e) => (n, lower e)), u.map (Option.map lower))) := by
  simp [sourceActions, targetActions, lower]
theorem rules_reify : targetRules = sourceRules.map lower := by
  simp [sourceRules, targetRules, lower]

-- All fuel levels preserve guards, failures and simultaneous old-row updates.
-- The model's fuel must be sufficient for the evaluated expression graph.
theorem checked_actions (valid : List Int → Bool) (fuel i : Nat) (old args : List Int) :
    (match sourceActions[i]? with
     | none => none
     | some (g, u) => some (checkedSourceAction valid sourceFunctions fuel g u old args)) =
    (match targetActions[i]? with
     | none => none
     | some (g, u) => some (checkedTargetAction valid targetFunctions fuel g u old args)) := by
  rw [actions_reify, functions_reify]
  simp only [List.getElem?_map]
  cases sourceActions[i]? with
  | none => rfl
  | some pair =>
    obtain ⟨g, u⟩ := pair
    simp only [Option.map_some, Option.some.injEq]
    exact checked_action_preservation valid sourceFunctions fuel g u old args

-- Every declared invariant and every pure function body is evaluated against
-- the independently decoded function table, not inlined as source text.
theorem rules_eval (fuel i : Nat) (env : List Int) :
    (sourceRules[i]?.map (fun e => sourceEval sourceFunctions fuel e env)) =
    (targetRules[i]?.map (fun e => rustEval targetFunctions fuel e env)) := by
  rw [rules_reify, functions_reify]
  simp [List.getElem?_map, expression_preservation, Function.comp_def]

theorem functions_eval (fuel i : Nat) (env : List Int) :
    (sourceFunctions[i]?.map (fun (arity, body) =>
      (arity, sourceEval sourceFunctions fuel body env))) =
    (targetFunctions[i]?.map (fun (arity, body) =>
      (arity, rustEval targetFunctions fuel body env))) := by
  rw [functions_reify]
  simp [List.getElem?_map, expression_preservation, Function.comp_def]

#print axioms ScalarCertificate.functions_reify
#print axioms ScalarCertificate.actions_reify
#print axioms ScalarCertificate.rules_reify
#print axioms ScalarCertificate.checked_actions
#print axioms ScalarCertificate.rules_eval
#print axioms ScalarCertificate.functions_eval
end ScalarCertificate
"#,
    );
    Ok(proof)
}

#[cfg(test)]
mod tests {
    use super::*;

    const COUNTER: &str = include_str!("../examples/keyed-counter.ral");

    #[test]
    fn emitted_counter_reifies_guard_operator_slots_assignment_and_keyed_metadata() {
        let program = crate::parser::parse(COUNTER).unwrap();
        let raw = crate::codegen::generate(&program).unwrap();
        let rust = attach_source(&raw, COUNTER);
        reify(&program, COUNTER, &rust).unwrap();
        for altered in [
            rust.replacen(
                "std::ops::Add::add(row[0], args[0])",
                "std::ops::Sub::sub(row[0], args[0])",
                1,
            ),
            rust.replacen("  if !((row[1] != 0))", "  if !(true)", 1),
            rust.replacen("args[0]", "row[0]", 1),
            rust.replacen("out[0] = next_0;", "out[0] = row[0];", 1),
            rust.replacen("keyed: true", "keyed: false", 1),
            rust.replacen("name: \"add\", keyed: true", "name: \"subtract\", keyed: true", 1),
            rust.replacen("return Err(\"enabled\")", "return Err(\"bypassed\")", 1),
            rust.replacen("const _RAL_CERTIFIED_SOURCE:", "const _OMITTED_SOURCE:", 1),
            rust.replacen("  Ok(())", "  println!(\"premature success\");\n  Ok(())", 1),
        ] {
            assert_ne!(rust, altered);
            assert!(
                reify(&program, COUNTER, &altered).is_err(),
                "mutated emitted artifact admitted"
            );
        }
        let different_source = COUNTER.replace(
            "type Count = Int[0, 1000000];",
            "type Count = Int[0, 1000000];\ntype Unused = Int[0, 1];",
        );
        let with_declaration = crate::parser::parse(&different_source).unwrap();
        assert!(
            reify(&with_declaration, &different_source, &rust).is_err(),
            "an omitted unused source declaration must break artifact binding"
        );
        let changed_keyed = COUNTER.replace("keyed transition add", "transition add");
        let changed_program = crate::parser::parse(&changed_keyed).unwrap();
        assert!(reify(&changed_program, &changed_keyed, &rust).is_err());
    }

    #[test]
    fn target_expression_decoder_rejects_partial_syntax_and_roundtrips_boolean_slot() {
        assert_eq!(
            target("(row[1] != 0)", &[false, true], 2, false, &[], false).unwrap(),
            ScalarExpr::Slot(1, true)
        );
        assert_eq!(
            target("(((row[1] != 0)) as i64)", &[false, true], 2, true, &[], false).unwrap(),
            ScalarExpr::Slot(1, true)
        );
        for invalid in [
            "(row[1] != 1)",
            "(row[2] != 0)",
            "row[1] + 1",
            "(row[1] != 0); panic!()",
            "std::ops::Div::div(row[0], row[0])",
        ] {
            assert!(
                target(invalid, &[false, true], 2, false, &[], false).is_err(),
                "{invalid}"
            );
        }
    }

    #[test]
    fn generated_forward_scalar_calls_reify_and_mutations_fail_closed() {
        let src = include_str!("../examples/scalar-calls.ral");
        let program = crate::parser::parse(src).unwrap();
        let raw = crate::codegen::generate(&program).unwrap();
        crate::lowering_validation::validate(&program, &raw).unwrap();
        let artifact = attach_source(&raw, src);
        reify(&program, src, &artifact).unwrap();
        for (before, after) in [
            (
                "let result: i64 = std::ops::Add::add(a0, a1);",
                "let result: i64 = std::ops::Sub::sub(a0, a1);",
            ),
            ("f1(a0, a1)", "f1(a1, a0)"),
            ("f2(row[0], std::ops::Add::add(row[0], args[0]))", "f2(row[0], (0i64))"),
            ("  if !((std::ops::Add::add(a0, a1) <= (1000i64)))", "  if !(true)"),
        ] {
            let altered = artifact.replacen(before, after, 1);
            assert_ne!(artifact, altered, "mutation absent from generated fixture: {before}");
            assert!(
                reify(&program, src, &altered).is_err(),
                "altered Rust admitted: {before}"
            );
        }
    }
    #[test]
    fn closed_enum_matches_and_contracts_reify_native_operations() {
        let src = include_str!("../examples/scalar-enums.ral");
        let program = crate::parser::parse(src).unwrap();
        let raw = crate::codegen::generate(&program).unwrap();
        let artifact = attach_source(&raw, src);
        reify(&program, src, &artifact).unwrap();
        for (old, new) in [
            ("(match a0 { 2i64 => 2i64,", "(match a0 { 3i64 => 2i64,"),
            ("0i64 => 1i64,", "0i64 => 2i64,"),
            ("1i64 => 2i64,", "0i64 => 2i64,"),
            ("let result: i64 = (match a0 {", "let result: i64 = (match 0i64 {"),
            (
                "pure function advance postcondition never_open failed",
                "pure function advance postcondition bypassed",
            ),
        ] {
            let altered = artifact.replacen(old, new, 1);
            assert_ne!(artifact, altered, "native mutation missing: {old}");
            assert!(reify(&program, src, &altered).is_err());
        }
    }

    #[test]
    fn ordered_function_contracts_and_callback_guards_reject_emitted_reordering() {
        let src = include_str!("../examples/scalar-failures.ral");
        let program = crate::parser::parse(src).unwrap();
        let raw = crate::codegen::generate(&program).unwrap();
        reify(&program, src, &attach_source(&raw, src)).unwrap();
        let swap = |first: &str, second: &str| {
            assert!(raw.contains(first) && raw.contains(second));
            let altered = raw
                .replacen(first, "__SWAPPING_GUARDS__", 1)
                .replacen(second, first, 1)
                .replacen("__SWAPPING_GUARDS__", second, 1);
            assert_ne!(altered, raw);
            assert!(
                reify(&program, src, &attach_source(&altered, src)).is_err(),
                "reordered emitted failures were certified"
            );
        };
        let line = |label: &str| {
            raw.lines()
                .find(|line| line.contains(label))
                .expect("expected emitted guard")
                .to_owned()
        };
        swap(
            &line("precondition seed_present failed"),
            &line("precondition ignored_present failed"),
        );
        swap(&line("return Err(\"initialized\")"), &line("return Err(\"positive\")"));
        let lazy = line("return Err(\"lazy\")");
        assert!(lazy.contains(" || "), "generated lazy guard lost short-circuit");
        let changed_lazy = lazy.replace(" || ", " && ");
        for (old, new) in [
            ("return Err(\"initialized\")", "return Err(\"positive\")"),
            (
                "panic!(\"pure function choose precondition seed_present failed\")",
                "panic!(\"pure function choose precondition ignored_present failed\")",
            ),
            (lazy.as_str(), changed_lazy.as_str()),
        ] {
            let altered = raw.replacen(old, new, 1);
            assert_ne!(raw, altered);
            assert!(reify(&program, src, &attach_source(&altered, src)).is_err());
        }
    }

    #[test]
    fn recursive_pure_function_is_not_certified() {
        let src = "type N = Int[0, 10]; fn cycle(x: N) -> N { cycle(x) }";
        let program = crate::parser::parse(src).unwrap();
        let raw = crate::codegen::generate(&program).unwrap();
        assert!(reify(&program, src, &attach_source(&raw, src)).is_err());
    }
}
