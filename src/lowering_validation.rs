//! Independent, fail-closed translation validator for Bool/i64/closed enums.
//!
//! Check the *entire* generated Rust compilation unit, not sampled outputs or a
//! source substring. A different lowering (including an extra statement, an
//! altered guard or premature response) fails structural validation. This is
//! NOT a checked semantic-refinement certificate.
//! The intended structural rule uses i64 slots for numeric and nominal closed
//! enum ordinals (Bool uses 0/1); arithmetic relies on sound SMT i64-safety
//! obligations, while `&&`/`||` and `if` remain lazy and `match` evaluates
//! its scrutinee once. Every `next_i` reads the immutable old row.
//!
//! The textual Rust syntax/semantics of this restricted template, the validator,
//! the existing VC generator and Z3, rustc, runtime protocol and SQLite remain
//! trusted. This is not a proof of the runtime/SQLite refinement. Any language
//! feature absent from the cases below is deliberately rejected by this route.
use crate::ast::*;
use std::collections::BTreeMap;
use std::fmt::Write;

type Env = BTreeMap<String, (String, String)>;
// Full-unit byte comparison binds the independent scalar printer to the
// emitted Rust; the certificate additionally decodes pure calls and their
// function bodies and checks the corresponding operational relation.
enum LoweredExpr {
    Integer(i64),
    Boolean(bool),
    EnumCase(usize),
    Slot { rust: String, boolean: bool },
    // Independently checked pure scalar calls; arguments retain Rust order.
    Call { rust: String, boolean: bool },
    Unary(UnaryOp, Box<Self>),
    Binary(BinaryOp, Box<Self>, Box<Self>),
    Conditional(Box<Self>, Box<Self>, Box<Self>),
    Match(Box<Self>, Vec<(usize, Self)>),
}

impl LoweredExpr {
    fn rust(&self) -> String {
        match self {
            Self::Integer(n) => format!("({n}i64)"),
            Self::Boolean(b) => b.to_string(),
            Self::EnumCase(n) => format!("{n}i64"),
            Self::Slot { rust, boolean } => {
                if *boolean {
                    format!("({rust} != 0)")
                } else {
                    rust.clone()
                }
            }
            Self::Call { rust, boolean } => {
                if *boolean {
                    format!("({rust} != 0)")
                } else {
                    rust.clone()
                }
            }
            Self::Unary(op, inner) => {
                let value = inner.rust();
                match op {
                    UnaryOp::Neg => format!("std::ops::Neg::neg({value})"),
                    UnaryOp::Not => format!("(!{value})"),
                }
            }
            Self::Binary(op, left, right) => {
                let l = left.rust();
                let r = right.rust();
                match op {
                    BinaryOp::Add => format!("std::ops::Add::add({l}, {r})"),
                    BinaryOp::Sub => format!("std::ops::Sub::sub({l}, {r})"),
                    BinaryOp::Mul => format!("std::ops::Mul::mul({l}, {r})"),
                    BinaryOp::Lt => format!("({l} < {r})"),
                    BinaryOp::Le => format!("({l} <= {r})"),
                    BinaryOp::Gt => format!("({l} > {r})"),
                    BinaryOp::Ge => format!("({l} >= {r})"),
                    BinaryOp::Eq => format!("({l} == {r})"),
                    BinaryOp::Ne => format!("({l} != {r})"),
                    BinaryOp::And => format!("({l} && {r})"),
                    BinaryOp::Or => format!("({l} || {r})"),
                }
            }
            Self::Conditional(condition, yes, no) => format!(
                "(if {} {{ {} }} else {{ {} }})",
                condition.rust(),
                yes.rust(),
                no.rust()
            ),
            Self::Match(scrutinee, arms) => {
                let mut rust = format!("(match {} {{", scrutinee.rust());
                for (case, arm) in arms {
                    write!(rust, " {case}i64 => {},", arm.rust()).unwrap();
                }
                rust.push_str(" _ => unreachable!(\"validated exhaustive match\"), })");
                rust
            }
        }
    }
}

struct Validator<'a> {
    program: &'a Program,
}

impl Validator<'_> {
    fn type_of(&self, e: &Expr, env: &Env) -> Result<String, String> {
        match &e.kind {
            ExprKind::Bool(_) => Ok("Bool".into()),
            ExprKind::Int(_) => Ok("Int".into()),
            ExprKind::Var(name) => env
                .get(name)
                .map(|binding| binding.1.clone())
                .ok_or_else(|| format!("unbound {name}")),
            ExprKind::Variant {
                ty,
                case,
                payload: None,
            } => {
                self.enum_case(ty, case)?;
                Ok(ty.clone())
            }
            ExprKind::Member { value, field } => {
                let ExprKind::Var(ty) = &value.kind else {
                    return Err("non-enum member".into());
                };
                self.enum_case(ty, field)?;
                Ok(ty.clone())
            }
            ExprKind::Unary { op, .. } => Ok(if *op == UnaryOp::Not { "Bool" } else { "Int" }.into()),
            ExprKind::Binary { op, .. } => Ok(if matches!(op, BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul) {
                "Int"
            } else {
                "Bool"
            }
            .into()),
            ExprKind::Call { name, .. } => self
                .program
                .functions
                .iter()
                .find(|f| &f.name == name)
                .map(|f| f.result.clone())
                .ok_or_else(|| format!("unknown function {name}")),
            ExprKind::If { yes, .. } => self.type_of(yes, env),
            ExprKind::Match { arms, .. } => self.type_of(&arms.first().ok_or("empty match")?.value, env),
            _ => Err("restricted validation requires scalar or closed enum expressions".into()),
        }
    }
    fn enum_case(&self, ty: &str, case: &str) -> Result<usize, String> {
        let decl = self
            .program
            .types
            .iter()
            .find(|t| t.name == ty)
            .ok_or("unknown enum type")?;
        let TypeShape::Enum(cases) = &decl.shape else {
            return Err("match requires an enum type".into());
        };
        cases
            .iter()
            .position(|name| name == case)
            .ok_or_else(|| format!("unknown enum case {ty}.{case}"))
    }

    fn slot(&self, e: &Expr, env: &Env) -> Result<String, String> {
        let rust = self.expression(e, env)?;
        Ok(if self.type_of(e, env)? == "Bool" {
            format!("(({rust}) as i64)")
        } else {
            rust
        })
    }

    fn expression(&self, e: &Expr, env: &Env) -> Result<String, String> {
        Ok(self.lower(e, env)?.rust())
    }

    fn lower(&self, e: &Expr, env: &Env) -> Result<LoweredExpr, String> {
        let Expr { kind: _, line: _ } = e;
        match &e.kind {
            ExprKind::Int(n) => Ok(LoweredExpr::Integer(*n)),
            ExprKind::Bool(b) => Ok(LoweredExpr::Boolean(*b)),
            ExprKind::Var(name) => {
                let (rust, ty) = env.get(name).ok_or_else(|| format!("unbound {name}"))?;
                Ok(LoweredExpr::Slot {
                    rust: rust.clone(),
                    boolean: ty == "Bool",
                })
            }
            ExprKind::Unary { op, expr } => Ok(LoweredExpr::Unary(*op, Box::new(self.lower(expr, env)?))),
            ExprKind::Binary { op, left, right } => Ok(LoweredExpr::Binary(
                *op,
                Box::new(self.lower(left, env)?),
                Box::new(self.lower(right, env)?),
            )),
            ExprKind::If { condition, yes, no } => Ok(LoweredExpr::Conditional(
                Box::new(self.lower(condition, env)?),
                Box::new(self.lower(yes, env)?),
                Box::new(self.lower(no, env)?),
            )),
            ExprKind::Call { name, args } => {
                let index = self
                    .program
                    .functions
                    .iter()
                    .position(|f| f.name == *name)
                    .ok_or_else(|| format!("unknown function {name}"))?;
                let mut arguments = Vec::with_capacity(args.len());
                for arg in args {
                    arguments.push(self.slot(arg, env)?);
                }
                Ok(LoweredExpr::Call {
                    rust: format!("f{index}({})", arguments.join(", ")),
                    boolean: self.program.functions[index].result == "Bool",
                })
            }
            ExprKind::Variant {
                ty,
                case,
                payload: None,
            } => Ok(LoweredExpr::EnumCase(self.enum_case(ty, case)?)),
            ExprKind::Member { value, field } => {
                let ExprKind::Var(ty) = &value.kind else {
                    return Err("non-enum member".into());
                };
                Ok(LoweredExpr::EnumCase(self.enum_case(ty, field)?))
            }
            ExprKind::Match { value, arms } => {
                let ty = self.type_of(value, env)?;
                let cases = self
                    .program
                    .types
                    .iter()
                    .find(|decl| decl.name == ty)
                    .and_then(|decl| {
                        if let TypeShape::Enum(cases) = &decl.shape {
                            Some(cases)
                        } else {
                            None
                        }
                    })
                    .ok_or("match scrutinee must have nominal enum type")?;
                if arms.len() != cases.len() {
                    return Err("enum match must be exhaustive".into());
                }
                let mut decoded = Vec::with_capacity(arms.len());
                let mut seen = vec![false; cases.len()];
                for arm in arms {
                    if arm.ty != ty || arm.binding.is_some() {
                        return Err("enum match arm has wrong nominal type or payload binding".into());
                    }
                    let case = self.enum_case(&arm.ty, &arm.case)?;
                    if seen[case] {
                        return Err("duplicate enum match case".into());
                    }
                    seen[case] = true;
                    decoded.push((case, self.lower(&arm.value, env)?));
                }
                Ok(LoweredExpr::Match(Box::new(self.lower(value, env)?), decoded))
            }
            ExprKind::Variant { payload: Some(_), .. }
            | ExprKind::Record { .. }
            | ExprKind::Convert { .. }
            | ExprKind::Decimal { .. }
            | ExprKind::BigInt { .. }
            | ExprKind::Rescale { .. }
            | ExprKind::Round { .. }
            | ExprKind::Multiply { .. }
            | ExprKind::Divide { .. }
            | ExprKind::Text { .. }
            | ExprKind::Bytes { .. }
            | ExprKind::Collection { .. }
            | ExprKind::CollectionOp { .. }
            | ExprKind::Length { .. } => Err("restricted validation does not support composite expressions".into()),
        }
    }

    fn descriptor(&self, field: &Field) -> Result<String, String> {
        let Field {
            name: _,
            ty: _,
            line: _,
        } = field;
        let kind = if field.ty == "Bool" {
            "Kind::Bool".to_owned()
        } else {
            let decl = self
                .program
                .types
                .iter()
                .find(|ty| ty.name == field.ty)
                .ok_or_else(|| format!("unknown field type {}", field.ty))?;
            match &decl.shape {
                TypeShape::Range { min, max } => format!("Kind::Int {{ min: {min}i64, max: {max}i64 }}"),
                TypeShape::Enum(cases) => format!("Kind::Enum(&{cases:?})"),
                _ => {
                    return Err(
                        "restricted validation requires Bool, bounded signed integer or closed enum fields".into(),
                    )
                }
            }
        };
        Ok(format!("Field {{ name: {:?}, kind: {} }}", field.name, kind))
    }

    fn expected(&self) -> Result<String, String> {
        // Deliberately exhaustive: adding an AST field must break compilation
        // until it is either validated here or explicitly rejected. No `..`.
        let Program {
            types: _,
            functions: _,
            tables: _,
            queries,
            coordinators,
            streams,
            collections,
            transactions,
            routes,
            clients,
            queues,
            jobs,
            stores,
            evolutions,
            retentions,
            crypto,
        } = self.program;
        if !coordinators.is_empty()
            || !streams.is_empty()
            || !collections.is_empty()
            || !transactions.is_empty()
            || !routes.is_empty()
            || !clients.is_empty()
            || !queues.is_empty()
            || !jobs.is_empty()
            || !stores.is_empty()
            || !evolutions.is_empty()
            || !retentions.is_empty()
            || !queries.is_empty()
            || !crypto.is_empty()
        {
            return Err("restricted validation does not support application extensions".into());
        }
        for decl in &self.program.types {
            let TypeDecl {
                name: _,
                shape: _,
                line: _,
            } = decl;
            match &decl.shape {
                TypeShape::Range { .. } | TypeShape::Enum(_) => (),
                TypeShape::Decimal { .. }
                | TypeShape::BigInt { .. }
                | TypeShape::Text { .. }
                | TypeShape::Bytes { .. }
                | TypeShape::Secret { .. }
                | TypeShape::Option(_)
                | TypeShape::Result { .. }
                | TypeShape::Record { .. }
                | TypeShape::Variant(_)
                | TypeShape::Collection { .. } => {
                    return Err(format!("restricted validation does not support type {}", decl.name))
                }
            }
        }
        // Pure scalar functions preserve ordered arguments and verify each
        // runtime contract in the same order as the reified call evaluator.
        let mut code = String::from("// Generated only after RAL verification; native expressions, not an AST interpreter.\n#![allow(unused_parens, unused_variables, unused_imports, dead_code)]\nuse ral_runtime::{Kind, Case, TypedValue, Apply, Check, Field, Rule, Transition, Table, Policy, BigInt, MultiTransition, RowBinding, Route, WireFormat, Queue, Job, WorkEffect, ObjectStore};\n");
        for (index, f) in self.program.functions.iter().enumerate() {
            let Function {
                name: _,
                params: _,
                result: _,
                requires: _,
                ensures: _,
                body: _,
                line: _,
            } = f;
            let mut env = Env::new();
            let mut parameters = Vec::new();
            for (i, param) in f.params.iter().enumerate() {
                self.descriptor(param)?;
                env.insert(param.name.clone(), (format!("a{i}"), param.ty.clone()));
                parameters.push(format!("a{i}: i64"));
            }
            self.descriptor(&Field {
                name: String::new(),
                ty: f.result.clone(),
                line: f.line,
            })?;
            if !f.requires.is_empty() || !f.ensures.is_empty() {
                writeln!(code, "fn f{index}({}) -> i64 {{", parameters.join(", ")).map_err(|e| e.to_string())?;
                for requirement in &f.requires {
                    writeln!(
                        code,
                        "  if !({}) {{ panic!({:?}); }}",
                        self.expression(&requirement.expr, &env)?,
                        format!("pure function {} precondition {} failed", f.name, requirement.name)
                    )
                    .map_err(|e| e.to_string())?;
                }
                writeln!(code, "  let result: i64 = {};", self.slot(&f.body, &env)?).map_err(|e| e.to_string())?;
                env.insert("result".to_owned(), ("result".to_owned(), f.result.clone()));
                for postcondition in &f.ensures {
                    writeln!(
                        code,
                        "  if !({}) {{ panic!({:?}); }}",
                        self.expression(&postcondition.expr, &env)?,
                        format!("pure function {} postcondition {} failed", f.name, postcondition.name)
                    )
                    .map_err(|e| e.to_string())?;
                }
                code.push_str("  result\n}\n");
            } else {
                writeln!(
                    code,
                    "fn f{index}({}) -> i64 {{ {} }}",
                    parameters.join(", "),
                    self.slot(&f.body, &env)?
                )
                .map_err(|e| e.to_string())?;
            }
        }
        for (ti, table) in self.program.tables.iter().enumerate() {
            let Table {
                name: _,
                fields: _,
                owner: _,
                tenant,
                policies,
                version,
                uniques,
                indexes,
                foreign_keys,
                audit,
                observe,
                invariants: _,
                transitions: _,
                line: _,
            } = table;
            if tenant.is_some()
                || !policies.is_empty()
                || version.is_some()
                || !uniques.is_empty()
                || !indexes.is_empty()
                || !foreign_keys.is_empty()
                || *audit
                || *observe
            {
                return Err("restricted validation does not support table extensions".into());
            }
            let mut row = Env::new();
            for (i, field) in table.fields.iter().enumerate() {
                self.descriptor(field)?;
                row.insert(format!("row.{}", field.name), (format!("row[{i}]"), field.ty.clone()));
            }
            for (ri, invariant) in table.invariants.iter().enumerate() {
                let NamedExpr {
                    name: _,
                    expr: _,
                    line: _,
                } = invariant;
                writeln!(
                    code,
                    "fn rule_{ti}_{ri}(row: &[i64]) -> bool {{ {} }}",
                    self.expression(&invariant.expr, &row)?
                )
                .map_err(|e| e.to_string())?;
            }
            for (ai, action) in table.transitions.iter().enumerate() {
                let Transition {
                    name: _,
                    keyed: _,
                    fence,
                    params: _,
                    requires: _,
                    ensures: _,
                    assignments: _,
                    line: _,
                } = action;
                if fence.is_some() {
                    return Err("restricted validation does not support fenced transitions".into());
                }
                let mut env = row.clone();
                for (i, param) in action.params.iter().enumerate() {
                    self.descriptor(param)?;
                    env.insert(param.name.clone(), (format!("args[{i}]"), param.ty.clone()));
                }
                writeln!(
                    code,
                    "fn action_{ti}_{ai}(row: &[i64], args: &[i64], out: &mut [i64]) -> Result<(), &'static str> {{"
                )
                .map_err(|e| e.to_string())?;
                for guard in &action.requires {
                    let NamedExpr {
                        name: _,
                        expr: _,
                        line: _,
                    } = guard;
                    writeln!(
                        code,
                        "  if !({}) {{ return Err({:?}); }}",
                        self.expression(&guard.expr, &env)?,
                        guard.name
                    )
                    .map_err(|e| e.to_string())?;
                }
                for (i, field) in table.fields.iter().enumerate() {
                    let expression = match action.assignments.iter().find(|a| a.field == field.name) {
                        Some(assignment) => {
                            let Assignment {
                                field: _,
                                value: _,
                                line: _,
                            } = assignment;
                            self.slot(&assignment.value, &env)?
                        }
                        None => format!("row[{i}]"),
                    };
                    writeln!(code, "  let next_{i}: i64 = {expression};").map_err(|e| e.to_string())?;
                }
                for i in 0..table.fields.len() {
                    writeln!(code, "  out[{i}] = next_{i};").map_err(|e| e.to_string())?;
                }
                code.push_str("  Ok(())\n}\n");
            }
        }
        code.push_str("static TABLES: &[Table] = &[\n");
        for (ti, table) in self.program.tables.iter().enumerate() {
            let owner = table
                .owner
                .as_ref()
                .map(|name| {
                    table
                        .fields
                        .iter()
                        .position(|f| f.name == *name)
                        .ok_or_else(|| format!("unknown ownership field {name}"))
                })
                .transpose()?;
            writeln!(
                code,
                "Table {{ name: {:?}, owner: {:?}, tenant: None, policies: &[\n], fields: &[",
                table.name, owner
            )
            .map_err(|e| e.to_string())?;
            for field in &table.fields {
                writeln!(code, "{},", self.descriptor(field)?).map_err(|e| e.to_string())?;
            }
            code.push_str("], invariants: &[\n");
            for (ri, rule) in table.invariants.iter().enumerate() {
                writeln!(
                    code,
                    "Rule {{ name: {:?}, check: Check::Scalar(rule_{ti}_{ri}) }},",
                    rule.name
                )
                .map_err(|e| e.to_string())?;
            }
            code.push_str("], transitions: &[\n");
            for (ai, action) in table.transitions.iter().enumerate() {
                writeln!(
                    code,
                    "Transition {{ name: {:?}, keyed: {}, fence: None, params: &[",
                    action.name, action.keyed
                )
                .map_err(|e| e.to_string())?;
                for field in &action.params {
                    writeln!(code, "{},", self.descriptor(field)?).map_err(|e| e.to_string())?;
                }
                writeln!(code, "], apply: Apply::Scalar(action_{ti}_{ai}) }},").map_err(|e| e.to_string())?;
            }
            code.push_str("] },\n");
        }
        code.push_str("];\nstatic MULTI: &[MultiTransition] = &[\n");
        code.push_str("];\nstatic CATALOG: ral_runtime::relational::Catalog<'static> = ral_runtime::relational::Catalog { tables: &[\n");
        code.push_str("] };\nstatic QUERIES: &[ral_runtime::relational::QuerySpec] = &[\n");
        code.push_str("];\nstatic ROUTES: &[Route] = &[\n");
        code.push_str("];\nstatic CLIENTS: &[ral_runtime::ClientSpec] = &[\n");
        code.push_str("];\nstatic STORES: &[ObjectStore] = &[\n");
        code.push_str("];\nstatic QUEUES: &[Queue] = &[\n");
        code.push_str("];\nstatic JOBS: &[Job] = &[\n");
        code.push_str("];\nstatic COORDINATORS: &[ral_runtime::coordination::Descriptor] = &[\n");
        code.push_str("];\nstatic EVOLUTIONS: &[ral_runtime::evolution::Evolution] = &[\n");
        code.push_str("];\nstatic RETENTIONS: &[ral_runtime::evolution::Retention] = &[\n");
        code.push_str("];\nstatic OBSERVED: &[ral_runtime::observability::ObservedTable] = &[\n");
        for table in &self.program.tables {
            writeln!(
                code,
                "ral_runtime::observability::ObservedTable {{ table: {:?}, events: false, audit: false }},",
                table.name
            )
            .map_err(|e| e.to_string())?;
        }
        code.push_str("];\nstatic CRYPTO: &[ral_runtime::crypto::CryptoSpec] = &[\n");
        code.push_str("];\nstatic APPLICATION: ral_runtime::Application = ral_runtime::Application {\n    tables: TABLES, catalog: &CATALOG, queries: QUERIES, multi: MULTI, routes: ROUTES, clients: CLIENTS,\n    stores: STORES, queues: QUEUES, jobs: JOBS, coordinators: COORDINATORS, crypto: CRYPTO,\n    evolutions: EVOLUTIONS, retentions: RETENTIONS, observed: OBSERVED,\n};\n");
        code.push_str("fn main() { let args: Vec<String> = std::env::args().collect(); if let Err(error) = ral_runtime::run_application(&APPLICATION) { eprintln!(\"{error}\"); std::process::exit(1); } }\n");
        Ok(code)
    }
}

/// Reject unsupported source constructs, metadata mismatches and generated code
/// differing even in one byte from the independent restricted template. The
/// caller must run SMT verification first and compile these same validated
/// bytes. This remains structural validation; it is not a native proof.
pub fn validate(program: &Program, generated: &str) -> Result<(), String> {
    // The generated unit is admitted only when the executable source model
    // also accepts its entire language profile; unsupported model branches
    // cannot be hidden by a matching Rust template.
    crate::semantics::Semantics::new(program)
        .map_err(|reason| format!("restricted source model rejected input: {reason:?}"))?;
    let expected = Validator { program }.expected()?;
    if generated != expected {
        let byte = generated
            .bytes()
            .zip(expected.bytes())
            .position(|(a, b)| a != b)
            .unwrap_or_else(|| generated.len().min(expected.len()));
        return Err(format!(
            "restricted lowering structural validation failed at Rust byte {byte}; refusing this native build"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const COUNTER: &str = include_str!("../examples/keyed-counter.ral");

    #[test]
    fn independently_validates_complete_keyed_counter_artifact() {
        let source = crate::parser::parse(COUNTER).unwrap();
        let emitted = crate::codegen::generate(&source).unwrap();
        validate(&source, &emitted).unwrap();
        for altered in [
            emitted.replacen(
                "std::ops::Add::add(row[0], args[0])",
                "std::ops::Sub::sub(row[0], args[0])",
                1,
            ),
            emitted.replacen("  out[0] = next_0;", "  out[0] = row[0];", 1),
            emitted.replacen("keyed: true", "keyed: false", 1),
            emitted.replacen("  Ok(())", "  println!(\"premature success\");\n  Ok(())", 1),
            emitted.replacen(
                "ral_runtime::run_application(&APPLICATION)",
                "println!(\"success\"); ral_runtime::run_application(&APPLICATION)",
                1,
            ),
        ] {
            assert_ne!(altered, emitted, "mutation must affect native code");
            assert!(validate(&source, &altered).is_err());
        }
        let changed_identity = COUNTER.replace("keyed transition add", "transition add");
        let changed = crate::parser::parse(&changed_identity).unwrap();
        assert!(validate(&changed, &emitted).is_err());
    }

    #[test]
    fn unsupported_features_never_pass_structural_validation() {
        let source = crate::parser::parse("type N = Int[0, 10]; record R { n: N; } table T { n: N; }").unwrap();
        let emitted = crate::codegen::generate(&source).unwrap();
        assert!(validate(&source, &emitted).is_err());
    }

    #[test]
    fn scalar_pure_functions_retain_structural_validation() {
        let function = crate::parser::parse(
            "type N = Int[0, 10]; fn id(n: N) -> N { n } table T { n: N; transition inc() { set n = id(row.n); } }",
        )
        .unwrap();
        let generated = crate::codegen::generate(&function).unwrap();
        validate(&function, &generated).unwrap();
        assert!(validate(&function, &generated.replacen("f0(row[0])", "row[0]", 1)).is_err());
    }

    #[test]
    fn closed_enum_nominal_matches_and_contracts_are_validated_as_full_unit() {
        let text = include_str!("../examples/scalar-enums.ral");
        let program = crate::parser::parse(text).unwrap();
        let emitted = crate::codegen::generate(&program).unwrap();
        validate(&program, &emitted).unwrap();
        for (old, new) in [
            ("2i64 => 2i64,", "3i64 => 2i64,"),
            ("0i64 => 1i64,", "0i64 => 2i64,"),
            ("1i64 => 2i64,", "0i64 => 2i64,"),
            ("let result: i64 = (match a0 {", "let result: i64 = (match 0i64 {"),
            (
                "Kind::Enum(&[\"Open\", \"Paused\", \"Closed\"])",
                "Kind::Enum(&[\"Paused\", \"Open\", \"Closed\"])",
            ),
            (
                "pure function advance postcondition never_open failed",
                "pure function advance postcondition bypassed",
            ),
        ] {
            let changed = emitted.replacen(old, new, 1);
            assert_ne!(emitted, changed, "missing native construct {old}");
            assert!(validate(&program, &changed).is_err(), "mutated enum unit admitted");
        }
    }
}
