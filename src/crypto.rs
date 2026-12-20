//! Closed effect language for named, role-scoped native crypto entry points.
//! This checker establishes information-flow and byte bounds; it is not a
//! cryptographic proof or a refinement of the native implementation.
use crate::ast::{CryptoDecl, CryptoExpr, Program, TypeShape};
use std::collections::HashSet;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Class {
    Public,
    Secret,
    Bool,
}
#[derive(Clone, Copy)]
pub struct Checked {
    pub class: Class,
    pub max: usize,
}

fn bytes(program: &Program, name: &str, secret: bool) -> Result<usize, String> {
    let ty = program
        .types
        .iter()
        .find(|ty| ty.name == name)
        .ok_or_else(|| format!("unknown crypto type {name}"))?;
    match (&ty.shape, secret) {
        (TypeShape::Bytes { max_bytes }, false) | (TypeShape::Secret { max_bytes }, true)
            if (1..=4096).contains(max_bytes) =>
        {
            Ok(*max_bytes)
        }
        _ => Err(format!(
            "crypto type {name} must be bounded {}",
            if secret { "Secret" } else { "Bytes" }
        )),
    }
}

fn arity(expr: &CryptoExpr, n: usize) -> Result<(), String> {
    if expr.args.len() == n {
        Ok(())
    } else {
        Err(format!("line {}: {} requires {n} operands", expr.line, expr.op))
    }
}
fn class(value: Checked, expected: Class, line: usize) -> Result<usize, String> {
    if value.class == expected {
        Ok(value.max)
    } else {
        Err(format!(
            "line {line}: secret/public classification mismatch in crypto operation"
        ))
    }
}

fn key(program: &Program, decl: &CryptoDecl, expr: &CryptoExpr, depth: usize) -> Result<(), String> {
    if expr.op != "secret" {
        return Err(format!(
            "line {}: cryptographic key must be an operator-provisioned secret reference",
            expr.line
        ));
    }
    class(infer(program, decl, expr, depth)?, Class::Secret, expr.line)?;
    Ok(())
}

pub fn infer(program: &Program, decl: &CryptoDecl, expr: &CryptoExpr, depth: usize) -> Result<Checked, String> {
    if depth > 32 {
        return Err(format!("line {}: crypto expression nesting exceeds 32", expr.line));
    }
    let operand = |i| infer(program, decl, &expr.args[i], depth + 1);
    let checked = match expr.op.as_str() {
        "secret" => {
            arity(expr, 2)?;
            let ty = &expr.args[0];
            let name = &expr.args[1];
            if !ty.args.is_empty()
                || !name.args.is_empty()
                || name.op.is_empty()
                || !name.op.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return Err(format!(
                    "line {}: operator secret requires literal Secret type and name",
                    expr.line
                ));
            }
            Checked {
                class: Class::Secret,
                max: bytes(program, &ty.op, true)?,
            }
        }
        "random" => {
            arity(expr, 1)?;
            let n = &expr.args[0];
            if !n.args.is_empty() {
                return Err(format!("line {}: random length must be a literal", expr.line));
            }
            let size: usize =
                n.op.parse()
                    .map_err(|_| format!("line {}: random length must be numeric", expr.line))?;
            if !(1..=4096).contains(&size) {
                return Err(format!("line {}: random length must be 1..4096", expr.line));
            }
            Checked {
                class: Class::Secret,
                max: size,
            }
        }
        "sha256" => {
            arity(expr, 1)?;
            let value = operand(0)?;
            if value.class == Class::Bool {
                return Err(format!("line {}: hash requires bounded bytes", expr.line));
            }
            Checked {
                class: Class::Public,
                max: 32,
            }
        }
        "mac" | "sign" => {
            arity(expr, 2)?;
            key(program, decl, &expr.args[0], depth + 1)?;
            class(operand(1)?, Class::Public, expr.line)?;
            Checked {
                class: Class::Public,
                max: if expr.op == "sign" { 64 } else { 32 },
            }
        }
        "verify_mac" | "verify_signature" => {
            arity(expr, 3)?;
            if expr.op == "verify_mac" {
                key(program, decl, &expr.args[0], depth + 1)?;
            } else {
                class(operand(0)?, Class::Public, expr.line)?;
            }
            class(operand(1)?, Class::Public, expr.line)?;
            class(operand(2)?, Class::Public, expr.line)?;
            Checked {
                class: Class::Bool,
                max: 0,
            }
        }
        "seal" => {
            arity(expr, 3)?;
            key(program, decl, &expr.args[0], depth + 1)?;
            let plain = operand(1)?;
            if plain.class == Class::Bool {
                return Err(format!(
                    "line {}: seal requires public bytes or checked secret plaintext",
                    expr.line
                ));
            }
            class(operand(2)?, Class::Public, expr.line)?;
            let size = plain
                .max
                .checked_add(28)
                .filter(|n| *n <= 4096)
                .ok_or_else(|| format!("line {}: sealed output exceeds 4096 bytes", expr.line))?;
            Checked {
                class: Class::Public,
                max: size,
            }
        }
        "open" => {
            arity(expr, 3)?;
            key(program, decl, &expr.args[0], depth + 1)?;
            let size = class(operand(1)?, Class::Public, expr.line)?;
            class(operand(2)?, Class::Public, expr.line)?;
            Checked {
                class: Class::Secret,
                max: size.saturating_sub(28),
            }
        }
        "password_hash" => {
            arity(expr, 1)?;
            class(operand(0)?, Class::Secret, expr.line)?;
            Checked {
                class: Class::Public,
                max: 48,
            }
        }
        "password_verify" => {
            arity(expr, 2)?;
            class(operand(0)?, Class::Secret, expr.line)?;
            class(operand(1)?, Class::Public, expr.line)?;
            Checked {
                class: Class::Bool,
                max: 0,
            }
        }
        "secret_equal" => {
            arity(expr, 2)?;
            class(operand(0)?, Class::Secret, expr.line)?;
            class(operand(1)?, Class::Secret, expr.line)?;
            Checked {
                class: Class::Bool,
                max: 0,
            }
        }
        other => {
            if !expr.args.is_empty() {
                return Err(format!("line {}: unknown crypto operation {other}", expr.line));
            }
            let param = decl
                .params
                .iter()
                .find(|p| p.name == other)
                .ok_or_else(|| format!("line {}: unknown crypto input {other}", expr.line))?;
            Checked {
                class: Class::Public,
                max: bytes(program, &param.ty, false)?,
            }
        }
    };
    Ok(checked)
}

pub fn check(program: &Program) -> Result<(), String> {
    let mut names = HashSet::new();
    for decl in &program.crypto {
        if !names.insert(&decl.name) || program.functions.iter().any(|f| f.name == decl.name) {
            return Err(format!("line {}: duplicate crypto entry {}", decl.line, decl.name));
        }
        if decl.roles.is_empty()
            || decl.roles.len() > 16
            || decl.roles.iter().any(|r| *r < 0)
            || decl.roles.iter().copied().collect::<HashSet<_>>().len() != decl.roles.len()
        {
            return Err(format!(
                "line {}: crypto roles must be distinct nonnegative integers (1..16)",
                decl.line
            ));
        }
        if decl.params.len() > 3 {
            return Err(format!(
                "line {}: crypto accepts at most three bounded public inputs",
                decl.line
            ));
        }
        let mut params = HashSet::new();
        for param in &decl.params {
            if !params.insert(&param.name)
                || matches!(
                    param.name.as_str(),
                    "secret"
                        | "random"
                        | "sha256"
                        | "mac"
                        | "verify_mac"
                        | "sign"
                        | "verify_signature"
                        | "seal"
                        | "open"
                        | "password_hash"
                        | "password_verify"
                        | "secret_equal"
                )
            {
                return Err(format!("line {}: duplicate or reserved crypto input", param.line));
            }
            bytes(program, &param.ty, false)?;
        }
        let output = infer(program, decl, &decl.body, 0)?;
        if decl.result == "Bool" {
            if output.class != Class::Bool {
                return Err(format!("line {}: crypto result must be Bool", decl.line));
            }
        } else {
            let max = bytes(program, &decl.result, false)?;
            if output.class != Class::Public || output.max > max {
                return Err(format!(
                    "line {}: secret or oversized crypto result cannot enter public output",
                    decl.line
                ));
            }
        }
    }
    Ok(())
}

pub fn render(program: &Program, decl: &CryptoDecl, expr: &CryptoExpr) -> Result<String, String> {
    let arg = |i| render(program, decl, &expr.args[i]);
    let text = match expr.op.as_str() {
        "secret" => format!(
            "ctx.secret({:?}, {})?",
            expr.args[1].op,
            bytes(program, &expr.args[0].op, true)?
        ),
        "random" => format!("ctx.random({})?", expr.args[0].op),
        "sha256" => {
            if infer(program, decl, &expr.args[0], 0)?.class == Class::Secret {
                format!("ctx.hash_secret(&({}))", arg(0)?)
            } else {
                format!("ctx.hash(&({}))", arg(0)?)
            }
        }
        "mac" => format!("ctx.mac(&({}), &({}))", arg(0)?, arg(1)?),
        "verify_mac" => format!("ctx.verify_mac(&({}), &({}), &({}))", arg(0)?, arg(1)?, arg(2)?),
        "sign" => format!("ctx.sign(&({}), &({}))?", arg(0)?, arg(1)?),
        "verify_signature" => format!("ctx.verify_signature(&({}), &({}), &({}))", arg(0)?, arg(1)?, arg(2)?),
        "seal" => {
            let method = if infer(program, decl, &expr.args[1], 0)?.class == Class::Secret {
                "seal_secret"
            } else {
                "seal"
            };
            format!("ctx.{method}(&({}), &({}), &({}))?", arg(0)?, arg(1)?, arg(2)?)
        }
        "open" => format!("ctx.open(&({}), &({}), &({}))?", arg(0)?, arg(1)?, arg(2)?),
        "password_hash" => format!("ctx.password_hash(&({}))?", arg(0)?),
        "password_verify" => format!("ctx.password_verify(&({}), &({}))", arg(0)?, arg(1)?),
        "secret_equal" => format!("ctx.secret_equal(&({}), &({}))", arg(0)?, arg(1)?),
        name => format!(
            "a{}",
            decl.params
                .iter()
                .position(|p| p.name == name)
                .ok_or_else(|| format!("unknown crypto input {name}"))?
        ),
    };
    Ok(text)
}
