use crate::ast::*;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::fmt::Write;

#[derive(Clone)]
struct Binding {
    rust: String,
    boolean: bool,
    ty: String,
}

struct Generator<'a> {
    program: &'a Program,
    next_binding: Cell<usize>,
}

impl Generator<'_> {
    fn kind(&self, name: &str) -> Result<String, String> {
        if name == "Bool" {
            return Ok("Kind::Bool".into());
        }
        let decl = self
            .program
            .types
            .iter()
            .find(|t| t.name == name)
            .ok_or_else(|| format!("unknown type {name} during lowering"))?;
        Ok(match &decl.shape {
            TypeShape::Range { min, max } => format!("Kind::Int {{ min: {min}i64, max: {max}i64 }}"),
            TypeShape::Decimal { scale, min, max } =>
                format!("Kind::Decimal {{ scale: {scale}, min: {min}i64, max: {max}i64 }}"),
            TypeShape::BigInt { bits } => format!("Kind::BigInt {{ bits: {bits} }}"),
            TypeShape::Text { max_bytes } => format!("Kind::Text {{ max_bytes: {max_bytes} }}"),
            TypeShape::Bytes { max_bytes } => format!("Kind::Bytes {{ max_bytes: {max_bytes} }}"),
            TypeShape::Enum(cases) => format!("Kind::Enum(&{:?})", cases),
            TypeShape::Record { fields, invariants } => format!("Kind::Record {{ fields: &[{}], check: {} }}",
                fields.iter().map(|field| self.field(field)).collect::<Result<Vec<_>,_>>()?.join(","),
                if invariants.is_empty() { "None".to_owned() } else {
                    let index = self.program.types.iter().position(|ty| ty.name == name)
                        .ok_or_else(|| format!("unknown record {name}"))?;
                    format!("Some(check_record_{index})")
                }),
            TypeShape::Option(item) => format!("Kind::Sum(&[Case {{ name: \"None\", payload: None }}, Case {{ name: \"Some\", payload: Some(&{}) }}])",
                self.kind(item)?),
            TypeShape::Result { ok, err } => format!("Kind::Sum(&[Case {{ name: \"Ok\", payload: Some(&{}) }}, Case {{ name: \"Err\", payload: Some(&{}) }}])",
                self.kind(ok)?, self.kind(err)?),
            TypeShape::Variant(cases) => format!("Kind::Sum(&[{}])",
                cases.iter().map(|case| Ok(format!("Case {{ name: {:?}, payload: {} }}", case.name,
                    match &case.payload { Some(ty) => format!("Some(&{})", self.kind(ty)?), None => "None".to_owned() })))
                    .collect::<Result<Vec<String>, String>>()?.join(",")),
            TypeShape::Collection { .. } | TypeShape::Secret { .. } => return Err(format!("{name} cannot cross the typed value boundary")),
        })
    }
    fn field(&self, field: &Field) -> Result<String, String> {
        Ok(format!(
            "Field {{ name: {:?}, kind: {} }}",
            field.name,
            self.kind(&field.ty)?
        ))
    }
    fn decode_typed(&self, name: &str, source: &str) -> Result<String, String> {
        if name == "Bool" {
            return Ok(format!("(match {source} {{ TypedValue::Bool(b) => i64::from(*b), _ => return Err(\"invalid Boolean parameter\") }})"));
        }
        let index = self
            .program
            .types
            .iter()
            .position(|ty| ty.name == name)
            .ok_or_else(|| format!("unknown type {name}"))?;
        Ok(match &self.program.types[index].shape {
            TypeShape::Range { .. } => format!("(match {source} {{ TypedValue::Int(n) => *n, _ => return Err(\"invalid integer parameter\") }})"),
            TypeShape::Decimal { .. } => format!("(match {source} {{ TypedValue::Decimal(n) => *n, _ => return Err(\"invalid decimal parameter\") }})"),
            TypeShape::Enum(_) => format!("(match {source} {{ TypedValue::Enum(n) => *n as i64, _ => return Err(\"invalid enum parameter\") }})"),
            TypeShape::Text { .. } => format!("(match {source} {{ TypedValue::Text(s) => S{index}(s.as_str()), _ => return Err(\"invalid text parameter\") }})"),
            TypeShape::Bytes { .. } => format!("(match {source} {{ TypedValue::Bytes(bytes) => S{index}(bytes.as_slice()), _ => return Err(\"invalid byte parameter\") }})"),
            TypeShape::BigInt { bits } => format!("(match {source} {{ TypedValue::BigInt(s) => BigInt::<{}>::parse_decimal(s, {bits}).map_err(|_| \"invalid bigint parameter\")?, _ => return Err(\"invalid bigint parameter\") }})", bits.div_ceil(64)),
            TypeShape::Record { fields, .. } => {
                let mut members = Vec::new();
                for (i, field) in fields.iter().enumerate() {
                    members.push(format!("f{i}: {}", self.decode_typed(&field.ty, &format!("values.get({i}).ok_or(\"short record\")?"))?));
                }
                format!("(match {source} {{ TypedValue::Record(values) if values.len() == {} => R{index} {{ {} }}, _ => return Err(\"invalid record parameter\") }})",
                    fields.len(), members.join(", "))
            }
            TypeShape::Option(_) | TypeShape::Result { .. } | TypeShape::Variant(_) => {
                let cases = self.sum_cases(name)?;
                let mut arms = Vec::new();
                for (tag, payload) in cases.iter().enumerate() {
                    let shape = match payload {
                        None => format!("({tag}, None) => U{index}::C{tag}"),
                        Some(ty) => format!("({tag}, Some(payload)) => U{index}::C{tag}({})", self.decode_typed(ty, "payload.as_ref()")?),
                    };
                    arms.push(shape);
                }
                format!("(match {source} {{ TypedValue::Sum {{ tag, payload }} => match (*tag, payload) {{ {}, _ => return Err(\"invalid sum parameter\") }}, _ => return Err(\"invalid sum parameter\") }})", arms.join(", "))
            }
            TypeShape::Collection { .. } | TypeShape::Secret { .. } => return Err(format!("{name} cannot cross the typed value boundary")),
        })
    }
    fn to_typed(&self, name: &str, source: &str) -> Result<String, String> {
        if name == "Bool" {
            return Ok(format!("TypedValue::Bool(({source}) != 0)"));
        }
        let index = self
            .program
            .types
            .iter()
            .position(|ty| ty.name == name)
            .ok_or_else(|| format!("unknown type {name}"))?;
        Ok(match &self.program.types[index].shape {
            TypeShape::Range { .. } => format!("TypedValue::Int({source})"),
            TypeShape::Decimal { .. } => format!("TypedValue::Decimal({source})"),
            TypeShape::Enum(_) => format!("TypedValue::Enum(({source}) as usize)"),
            TypeShape::Text { .. } => format!("TypedValue::Text(({source}).0.to_owned())"),
            TypeShape::Bytes { .. } => format!("TypedValue::Bytes(({source}).0.to_vec())"),
            TypeShape::BigInt { .. } => format!("TypedValue::BigInt(({source}).to_string())"),
            TypeShape::Record { fields, .. } => {
                let parts = fields
                    .iter()
                    .enumerate()
                    .map(|(i, field)| self.to_typed(&field.ty, &format!("value.f{i}")))
                    .collect::<Result<Vec<_>, String>>()?;
                format!(
                    "({{ let value = {source}; TypedValue::Record(vec![{}]) }})",
                    parts.join(", ")
                )
            }
            TypeShape::Option(_) | TypeShape::Result { .. } | TypeShape::Variant(_) => {
                let cases = self.sum_cases(name)?;
                let mut arms = Vec::new();
                for (tag, payload) in cases.iter().enumerate() {
                    let body = match payload {
                        Some(ty) => format!(
                            "TypedValue::Sum {{ tag: {tag}, payload: Some(Box::new({})) }}",
                            self.to_typed(ty, "value")?
                        ),
                        None => format!("TypedValue::Sum {{ tag: {tag}, payload: None }}"),
                    };
                    arms.push(format!(
                        "U{index}::C{tag}{} => {body}",
                        if payload.is_some() { "(value)" } else { "" }
                    ));
                }
                format!("(match {source} {{ {} }})", arms.join(", "))
            }
            TypeShape::Collection { .. } | TypeShape::Secret { .. } => {
                return Err(format!("{name} cannot cross the typed value boundary"))
            }
        })
    }
    fn sum_cases<'b>(&'b self, name: &str) -> Result<Vec<Option<&'b str>>, String> {
        let decl = self
            .program
            .types
            .iter()
            .find(|ty| ty.name == name)
            .ok_or_else(|| format!("unknown sum {name}"))?;
        match &decl.shape {
            TypeShape::Option(payload) => Ok(vec![None, Some(payload)]),
            TypeShape::Result { ok, err } => Ok(vec![Some(ok), Some(err)]),
            TypeShape::Variant(cases) => Ok(cases.iter().map(|case| case.payload.as_deref()).collect()),
            _ => Err(format!("{name} is not a sum")),
        }
    }
    fn typed(&self, name: &str) -> Result<bool, String> {
        if name == "Bool" {
            return Ok(false);
        }
        let shape = &self
            .program
            .types
            .iter()
            .find(|ty| ty.name == name)
            .ok_or_else(|| format!("unknown type {name}"))?
            .shape;
        if matches!(shape, TypeShape::Collection { .. } | TypeShape::Secret { .. }) {
            return Err(format!("{name} is opaque and cannot cross the typed value boundary"));
        }
        Ok(!matches!(shape, TypeShape::Range { .. } | TypeShape::Enum(_)))
    }
    fn typed_table(&self, table: &Table) -> Result<bool, String> {
        for field in &table.fields {
            if self.typed(&field.ty)? {
                return Ok(true);
            }
        }
        for action in &table.transitions {
            for field in &action.params {
                if self.typed(&field.ty)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
    fn borrowed_type(&self, name: &str) -> Result<bool, String> {
        if name == "Bool" {
            return Ok(false);
        }
        let decl = self
            .program
            .types
            .iter()
            .find(|t| t.name == name)
            .ok_or_else(|| format!("unknown type {name} during lowering"))?;
        match &decl.shape {
            TypeShape::Text { .. } | TypeShape::Bytes { .. } => Ok(true),
            TypeShape::Record { fields, .. } => fields
                .iter()
                .try_fold(false, |borrowed, field| Ok(borrowed || self.borrowed_type(&field.ty)?)),
            TypeShape::Option(payload) => self.borrowed_type(payload),
            TypeShape::Result { ok, err } => Ok(self.borrowed_type(ok)? || self.borrowed_type(err)?),
            TypeShape::Variant(cases) => cases.iter().try_fold(false, |borrowed, case| {
                Ok(borrowed
                    || match &case.payload {
                        Some(ty) => self.borrowed_type(ty)?,
                        None => false,
                    })
            }),
            _ => Ok(false),
        }
    }

    fn rust_type(&self, name: &str) -> Result<String, String> {
        if name == "Bool" {
            return Ok("i64".to_owned());
        }
        let index = self
            .program
            .types
            .iter()
            .position(|t| t.name == name)
            .ok_or_else(|| format!("unknown type {name} during lowering"))?;
        Ok(match &self.program.types[index].shape {
            TypeShape::Record { .. } => {
                if self.borrowed_type(name)? {
                    format!("R{index}<'a>")
                } else {
                    format!("R{index}")
                }
            }
            TypeShape::Text { .. } | TypeShape::Bytes { .. } => format!("S{index}<'a>"),
            TypeShape::Collection {
                kind, key, capacity, ..
            } => {
                let name = match kind {
                    CollectionKind::Seq => "Seq",
                    CollectionKind::Set => "Set",
                    CollectionKind::Map => "Map",
                };
                let row = self
                    .program
                    .types
                    .iter()
                    .find(|decl| decl.name == *key)
                    .is_some_and(|decl| matches!(decl.shape, TypeShape::Record { .. }));
                if row && *kind == CollectionKind::Seq {
                    format!("ral_runtime::collection::Seq<{capacity}, (i64, i64, i64)>")
                } else {
                    format!("ral_runtime::collection::{name}<{capacity}>")
                }
            }
            TypeShape::Option(_) | TypeShape::Result { .. } | TypeShape::Variant(_) => {
                if self.borrowed_type(name)? {
                    format!("U{index}<'a>")
                } else {
                    format!("U{index}")
                }
            }
            TypeShape::BigInt { bits } => format!("BigInt<{}>", bits.div_ceil(64)),
            TypeShape::Secret { .. } => return Err("Secret cannot enter ordinary Rust value lowering".into()),
            TypeShape::Range { .. } | TypeShape::Decimal { .. } | TypeShape::Enum(_) => "i64".to_owned(),
        })
    }

    fn expr_type(&self, expr: &Expr, env: &BTreeMap<String, Binding>) -> Result<String, String> {
        match &expr.kind {
            ExprKind::Var(name) => env
                .get(name)
                .map(|b| b.ty.clone())
                .ok_or_else(|| format!("unbound {name}")),
            ExprKind::Record { ty, .. }
            | ExprKind::Variant { ty, .. }
            | ExprKind::Convert { ty, .. }
            | ExprKind::Decimal { ty, .. }
            | ExprKind::BigInt { ty, .. }
            | ExprKind::Rescale { ty, .. }
            | ExprKind::Round { ty, .. }
            | ExprKind::Multiply { ty, .. }
            | ExprKind::Divide { ty, .. }
            | ExprKind::Text { ty, .. }
            | ExprKind::Bytes { ty, .. }
            | ExprKind::Length { ty, .. }
            | ExprKind::Collection { ty, .. } => Ok(ty.clone()),
            ExprKind::CollectionOp { result, source, .. } => {
                result.clone().map(Ok).unwrap_or_else(|| self.expr_type(source, env))
            }
            ExprKind::Member { value, field } => {
                if let ExprKind::Var(name) = &value.kind {
                    if !env.contains_key(name) && self.program.types.iter().any(|t| t.name == *name) {
                        return Ok(name.clone());
                    }
                }
                let name = self.expr_type(value, env)?;
                let decl = self
                    .program
                    .types
                    .iter()
                    .find(|t| t.name == name)
                    .ok_or_else(|| format!("unknown record type {name}"))?;
                let TypeShape::Record { fields, .. } = &decl.shape else {
                    return Err(format!("{name} is not a record"));
                };
                fields
                    .iter()
                    .find(|f| f.name == *field)
                    .map(|f| f.ty.clone())
                    .ok_or_else(|| format!("missing record field {field}"))
            }
            ExprKind::Call { name, .. } => self
                .program
                .functions
                .iter()
                .find(|f| f.name == *name)
                .map(|f| f.result.clone())
                .ok_or_else(|| format!("unknown function {name}")),
            ExprKind::If { yes, .. } => self.expr_type(yes, env),
            ExprKind::Match { arms, .. } => {
                let first = arms.first().ok_or_else(|| "empty match".to_owned())?;
                self.expr_type(&first.value, &self.arm_env(first, env, "")?)
            }
            ExprKind::Bool(_) => Ok("Bool".to_owned()),
            ExprKind::Int(_) | ExprKind::Unary { .. } | ExprKind::Binary { .. } => {
                Err("expression type unavailable for record projection".to_owned())
            }
        }
    }

    fn record_field(&self, ty: &str, field: &str) -> Result<(usize, String), String> {
        let declaration = self
            .program
            .types
            .iter()
            .find(|t| t.name == ty)
            .ok_or_else(|| format!("unknown record {ty}"))?;
        let TypeShape::Record { fields, .. } = &declaration.shape else {
            return Err(format!("{ty} is not a record"));
        };
        fields
            .iter()
            .enumerate()
            .find(|(_, f)| f.name == field)
            .map(|(index, f)| (index, f.ty.clone()))
            .ok_or_else(|| format!("unknown field {ty}.{field}"))
    }

    fn boolean(&self, expr: &Expr, env: &BTreeMap<String, Binding>) -> Result<bool, String> {
        Ok(match &expr.kind {
            ExprKind::Bool(_) => true,
            ExprKind::Int(_)
            | ExprKind::Variant { .. }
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
            | ExprKind::Length { .. }
            | ExprKind::Collection { .. }
            | ExprKind::CollectionOp { .. } => false,
            ExprKind::Var(name) => {
                env.get(name)
                    .ok_or_else(|| format!("unbound {name} during lowering"))?
                    .boolean
            }
            ExprKind::Member { value, field } => {
                if let ExprKind::Var(name) = &value.kind {
                    if !env.contains_key(name) {
                        false
                    } else {
                        self.record_field(&self.expr_type(value, env)?, field)?.1 == "Bool"
                    }
                } else {
                    self.record_field(&self.expr_type(value, env)?, field)?.1 == "Bool"
                }
            }
            ExprKind::Unary { op, .. } => *op == UnaryOp::Not,
            ExprKind::Binary { op, .. } => !matches!(op, BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul),
            ExprKind::Call { name, .. } => {
                self.program
                    .functions
                    .iter()
                    .find(|f| f.name == *name)
                    .ok_or_else(|| format!("unknown function {name} during lowering"))?
                    .result
                    == "Bool"
            }
            ExprKind::If { yes, .. } => self.boolean(yes, env)?,
            ExprKind::Match { arms, .. } => {
                let arm = arms.first().ok_or("empty match during lowering")?;
                self.boolean(&arm.value, &self.arm_env(arm, env, "")?)?
            }
        })
    }

    fn value(&self, expr: &Expr, env: &BTreeMap<String, Binding>) -> Result<String, String> {
        let rendered = self.expr(expr, env)?;
        Ok(if self.boolean(expr, env)? {
            format!("(({rendered}) as i64)")
        } else {
            rendered
        })
    }

    fn variant(&self, ty: &str, case: &str) -> Result<usize, String> {
        let decl = self
            .program
            .types
            .iter()
            .find(|t| t.name == ty)
            .ok_or("unknown enum during lowering")?;
        match &decl.shape {
            TypeShape::Enum(cases) => cases
                .iter()
                .position(|c| c == case)
                .ok_or_else(|| "unknown enum case during lowering".into()),
            _ => Err("non-enum used as enum during lowering".into()),
        }
    }

    fn is_sum(&self, ty: &str) -> Result<bool, String> {
        if ty == "Bool" {
            return Ok(false);
        }
        let decl = self
            .program
            .types
            .iter()
            .find(|t| t.name == ty)
            .ok_or_else(|| format!("unknown type {ty} during lowering"))?;
        Ok(matches!(
            &decl.shape,
            TypeShape::Option(_) | TypeShape::Result { .. } | TypeShape::Variant(_)
        ))
    }

    fn sum_case<'a>(&'a self, ty: &str, case: &str) -> Result<(i64, Option<&'a str>), String> {
        let decl = self
            .program
            .types
            .iter()
            .find(|t| t.name == ty)
            .ok_or_else(|| format!("unknown type {ty} during lowering"))?;
        match (&decl.shape, case) {
            (TypeShape::Option(_), "None") => Ok((0, None)),
            (TypeShape::Option(payload), "Some") => Ok((1, Some(payload))),
            (TypeShape::Result { ok, .. }, "Ok") => Ok((0, Some(ok))),
            (TypeShape::Result { err, .. }, "Err") => Ok((1, Some(err))),
            (TypeShape::Variant(cases), name) => cases
                .iter()
                .enumerate()
                .find(|(_, c)| c.name == name)
                .map(|(i, c)| (i as i64, c.payload.as_deref()))
                .ok_or_else(|| format!("invalid variant case {ty}.{case} during lowering")),
            _ => Err(format!("invalid sum case {ty}.{case} during lowering")),
        }
    }

    fn arm_env(
        &self,
        arm: &MatchArm,
        env: &BTreeMap<String, Binding>,
        rust: &str,
    ) -> Result<BTreeMap<String, Binding>, String> {
        let mut scoped = env.clone();
        if let Some(name) = &arm.binding {
            let (_, payload) = self.sum_case(&arm.ty, &arm.case)?;
            let ty = payload.ok_or_else(|| format!("case {}.{} has no payload during lowering", arm.ty, arm.case))?;
            scoped.insert(
                name.clone(),
                Binding {
                    rust: rust.to_owned(),
                    boolean: ty == "Bool",
                    ty: ty.to_owned(),
                },
            );
        }
        Ok(scoped)
    }

    fn match_arm(&self, arm: &MatchArm, env: &BTreeMap<String, Binding>, sum: bool) -> Result<String, String> {
        if sum {
            let (tag, payload) = self.sum_case(&arm.ty, &arm.case)?;
            let index = self
                .program
                .types
                .iter()
                .position(|ty| ty.name == arm.ty)
                .ok_or_else(|| format!("unknown sum {}", arm.ty))?;
            if payload.is_some() != arm.binding.is_some() {
                return Err(format!(
                    "wrong payload binding for {}.{} during lowering",
                    arm.ty, arm.case
                ));
            }
            if payload.is_some() {
                let id = self.next_binding.get();
                self.next_binding.set(id + 1);
                let local = format!("__ral_payload_{id}");
                let scoped = self.arm_env(arm, env, &local)?;
                Ok(format!(
                    "U{index}::C{tag}({local}) => {},",
                    self.expr(&arm.value, &scoped)?
                ))
            } else {
                Ok(format!("U{index}::C{tag} => {},", self.expr(&arm.value, env)?))
            }
        } else {
            if arm.binding.is_some() {
                return Err(format!(
                    "enum case {}.{} cannot bind a payload during lowering",
                    arm.ty, arm.case
                ));
            }
            Ok(format!(
                "{}i64 => {},",
                self.variant(&arm.ty, &arm.case)?,
                self.expr(&arm.value, env)?
            ))
        }
    }

    fn expr(&self, expr: &Expr, env: &BTreeMap<String, Binding>) -> Result<String, String> {
        Ok(match &expr.kind {
            ExprKind::Int(n) => format!("({n}i64)"),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Var(name) => {
                let binding = env.get(name).ok_or_else(|| format!("unbound {name} during lowering"))?;
                if binding.boolean {
                    format!("({} != 0)", binding.rust)
                } else {
                    binding.rust.clone()
                }
            }
            ExprKind::Variant { ty, case, payload } => {
                if self.is_sum(ty)? {
                    let (tag, expected) = self.sum_case(ty, case)?;
                    let index = self
                        .program
                        .types
                        .iter()
                        .position(|name| name.name == *ty)
                        .ok_or_else(|| format!("unknown sum {ty}"))?;
                    match (expected, payload) {
                        (None, None) => format!("U{index}::C{tag}"),
                        (Some(_), Some(value)) => format!("U{index}::C{tag}({})", self.value(value, env)?),
                        _ => return Err(format!("wrong payload arity for {ty}.{case} during lowering")),
                    }
                } else if payload.is_none() {
                    format!("{}i64", self.variant(ty, case)?)
                } else {
                    return Err(format!("enum case {ty}.{case} cannot have a payload during lowering"));
                }
            }
            ExprKind::Text { ty, value } => {
                let index = self
                    .program
                    .types
                    .iter()
                    .position(|t| t.name == *ty)
                    .ok_or_else(|| format!("unknown text type {ty}"))?;
                format!("S{index}({value:?})")
            }
            ExprKind::Bytes { ty, value } => {
                let index = self
                    .program
                    .types
                    .iter()
                    .position(|t| t.name == *ty)
                    .ok_or_else(|| format!("unknown byte type {ty}"))?;
                format!("S{index}(&{value:?})")
            }
            ExprKind::Collection { ty, items } => {
                let declaration = self
                    .program
                    .types
                    .iter()
                    .find(|decl| decl.name == *ty)
                    .ok_or_else(|| format!("unknown collection type {ty}"))?;
                let TypeShape::Collection { kind, capacity, .. } = &declaration.shape else {
                    return Err(format!("{ty} is not a collection"));
                };
                let values = items
                    .iter()
                    .map(|(key, value)| {
                        let key = self.value(key, env)?;
                        Ok::<_, String>(match value {
                            Some(value) => format!("({key}, {})", self.value(value, env)?),
                            None => key,
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?
                    .join(", ");
                let name = match kind {
                    CollectionKind::Seq => "Seq",
                    CollectionKind::Set => "Set",
                    CollectionKind::Map => "Map",
                };
                format!("ral_runtime::collection::{name}::<{capacity}>::from_array([{values}])")
            }
            ExprKind::CollectionOp {
                op,
                result,
                source,
                other,
                args,
            } => {
                let source = self.expr(source, env)?;
                if *op == CollectionOp::Join {
                    let right = other.as_ref().ok_or("join requires right Map")?;
                    let right_type = self.expr_type(right, env)?;
                    let right_decl = self
                        .program
                        .types
                        .iter()
                        .find(|decl| decl.name == right_type)
                        .ok_or("unknown join right Map")?;
                    let out_decl = self
                        .program
                        .types
                        .iter()
                        .find(|decl| Some(&decl.name) == result.as_ref())
                        .ok_or("unknown join output Seq")?;
                    let (
                        TypeShape::Collection {
                            capacity: right_cap, ..
                        },
                        TypeShape::Collection { capacity: out_cap, .. },
                    ) = (&right_decl.shape, &out_decl.shape)
                    else {
                        return Err("join requires declared bounded collections".into());
                    };
                    let right = self.expr(right, env)?;
                    format!("({source}).join::<{right_cap}, {out_cap}>({right})")
                } else if *op == CollectionOp::Group {
                    let name = result.as_ref().ok_or("group requires result Map")?;
                    let declaration = self
                        .program
                        .types
                        .iter()
                        .find(|decl| decl.name == *name)
                        .ok_or("unknown group result")?;
                    let TypeShape::Collection { capacity, .. } = &declaration.shape else {
                        return Err("group requires collection result".into());
                    };
                    format!("({source}).group::<{capacity}>()")
                } else {
                    let method = match op {
                        CollectionOp::Add => "add",
                        CollectionOp::Remove => "remove",
                        CollectionOp::Find => "find",
                        CollectionOp::Filter => "filter",
                        CollectionOp::SortAsc => "sort_asc",
                        CollectionOp::SortDesc => "sort_desc",
                        CollectionOp::Fold => "fold",
                        CollectionOp::Group | CollectionOp::Join => {
                            return Err("join result not supported by native pure collection ABI".into())
                        }
                    };
                    let args = args
                        .iter()
                        .map(|arg| self.value(arg, env))
                        .collect::<Result<Vec<_>, _>>()?
                        .join(", ");
                    if *op == CollectionOp::Find {
                        let name = result.as_ref().ok_or("find requires declared Option result")?;
                        let index = self
                            .program
                            .types
                            .iter()
                            .position(|ty| ty.name == *name)
                            .ok_or_else(|| format!("unknown find result {name}"))?;
                        format!("(match ({source}).find({args}) {{ (0, _) => U{index}::C0, (1, value) => U{index}::C1(value), _ => unreachable!(\"bounded collection find\") }})")
                    } else {
                        format!("({source}).{method}({args})")
                    }
                }
            }
            ExprKind::Length { value, .. } => format!("(({}).0.len() as i64)", self.expr(value, env)?),
            ExprKind::Decimal {
                ty,
                negative,
                integral,
                fractional,
            } => {
                let decl = self
                    .program
                    .types
                    .iter()
                    .find(|t| t.name == *ty)
                    .ok_or_else(|| format!("unknown decimal type {ty}"))?;
                let TypeShape::Decimal { scale, .. } = decl.shape else {
                    return Err(format!("{ty} is not a decimal type"));
                };
                format!("{}i64", decimal_raw(*negative, *integral, fractional, scale)?)
            }
            ExprKind::BigInt { ty, decimal } => {
                let decl = self
                    .program
                    .types
                    .iter()
                    .find(|t| t.name == *ty)
                    .ok_or_else(|| format!("unknown big integer type {ty}"))?;
                let TypeShape::BigInt { bits } = decl.shape else {
                    return Err(format!("{ty} is not a big integer type"));
                };
                let (negative, limbs) = bigint_limbs(bits, decimal)?;
                format!(
                    "BigInt::<{}>::from_verified_limbs({negative}, {:?})",
                    limbs.len(),
                    limbs
                )
            }
            ExprKind::Rescale { ty, value } => {
                let from = self.expr_type(value, env)?;
                let source = self
                    .program
                    .types
                    .iter()
                    .find(|t| t.name == from)
                    .ok_or_else(|| format!("unknown decimal type {from}"))?;
                let target = self
                    .program
                    .types
                    .iter()
                    .find(|t| t.name == *ty)
                    .ok_or_else(|| format!("unknown decimal type {ty}"))?;
                let (TypeShape::Decimal { scale: a, .. }, TypeShape::Decimal { scale: b, .. }) =
                    (&source.shape, &target.shape)
                else {
                    return Err("rescale requires decimal types".to_owned());
                };
                let value = self.value(value, env)?;
                if a <= b {
                    format!("std::ops::Mul::mul({value}, {}i64)", 10_i64.pow(u32::from(b - a)))
                } else {
                    format!("({value} / {}i64)", 10_i64.pow(u32::from(a - b)))
                }
            }
            ExprKind::Round { ty, value } => {
                let from = self.expr_type(value, env)?;
                let source = self
                    .program
                    .types
                    .iter()
                    .find(|t| t.name == from)
                    .ok_or_else(|| format!("unknown decimal type {from}"))?;
                let target = self
                    .program
                    .types
                    .iter()
                    .find(|t| t.name == *ty)
                    .ok_or_else(|| format!("unknown decimal type {ty}"))?;
                let (TypeShape::Decimal { scale: a, .. }, TypeShape::Decimal { scale: b, .. }) =
                    (&source.shape, &target.shape)
                else {
                    return Err("round requires decimal types".to_owned());
                };
                if a <= b {
                    return Err("round requires a strictly coarser target scale".to_owned());
                }
                let divisor = 10_i64.pow(u32::from(a - b));
                let value = self.value(value, env)?;
                format!(
                    "({{ let raw = ({value}) as i128; let d = {divisor}i128; \
                    (if raw >= 0 {{ (raw + d / 2) / d }} else {{ -((-raw + d / 2) / d) }}) as i64 }})"
                )
            }
            ExprKind::Multiply { ty, left, right } | ExprKind::Divide { ty, left, right } => {
                let a_type = self.expr_type(left, env)?;
                let b_type = self.expr_type(right, env)?;
                let shape = |name: &str| -> Result<i32, String> {
                    let decl = self
                        .program
                        .types
                        .iter()
                        .find(|t| t.name == name)
                        .ok_or_else(|| format!("unknown decimal type {name}"))?;
                    let TypeShape::Decimal { scale, .. } = decl.shape else {
                        return Err(format!("{name} is not decimal"));
                    };
                    Ok(i32::from(scale))
                };
                let (target, sa, sb) = (shape(ty)?, shape(&a_type)?, shape(&b_type)?);
                let divide = matches!(&expr.kind, ExprKind::Divide { .. });
                let power = if divide { sb + target - sa } else { target - sa - sb };
                let factor = 10_i128.pow(power.unsigned_abs());
                let (numerator, denominator) = if divide {
                    if power >= 0 {
                        (format!("a * {factor}i128"), "b".to_owned())
                    } else {
                        ("a".to_owned(), format!("b * {factor}i128"))
                    }
                } else if power >= 0 {
                    (format!("a * b * {factor}i128"), "1i128".to_owned())
                } else {
                    ("a * b".to_owned(), format!("{factor}i128"))
                };
                let (a, b) = (self.value(left, env)?, self.value(right, env)?);
                format!(
                    "({{ let a = ({a}) as i128; let b = ({b}) as i128; \
                    (({numerator}) / ({denominator})) as i64 }})"
                )
            }
            ExprKind::Record { ty, fields } => {
                let index = self
                    .program
                    .types
                    .iter()
                    .position(|t| t.name == *ty)
                    .ok_or_else(|| format!("unknown record type {ty}"))?;
                let TypeShape::Record { fields: declared, .. } = &self.program.types[index].shape else {
                    return Err(format!("{ty} is not a record"));
                };
                let mut parts = Vec::new();
                for (i, field) in declared.iter().enumerate() {
                    let (_, value) = fields
                        .iter()
                        .find(|(name, _)| name == &field.name)
                        .ok_or_else(|| format!("missing record field {ty}.{}", field.name))?;
                    parts.push(format!("f{i}: {}", self.value(value, env)?));
                }
                format!("R{index} {{ {} }}", parts.join(", "))
            }
            ExprKind::Member { value, field } => {
                if let ExprKind::Var(name) = &value.kind {
                    if !env.contains_key(name) && self.program.types.iter().any(|t| t.name == *name) {
                        if self.is_sum(name)? {
                            let (tag, payload) = self.sum_case(name, field)?;
                            if payload.is_none() {
                                let index = self
                                    .program
                                    .types
                                    .iter()
                                    .position(|ty| ty.name == *name)
                                    .ok_or_else(|| format!("unknown sum {name}"))?;
                                return Ok(format!("U{index}::C{tag}"));
                            }
                            return Err(format!("{name}.{field} requires a payload"));
                        }
                        return Ok(format!("{}i64", self.variant(name, field)?));
                    }
                }
                let ty = self.expr_type(value, env)?;
                let (index, field_ty) = self.record_field(&ty, field)?;
                let projected = format!("({}).f{index}", self.expr(value, env)?);
                if field_ty == "Bool" {
                    format!("({projected} != 0)")
                } else {
                    projected
                }
            }
            ExprKind::Convert { value, .. } => self.value(value, env)?,
            ExprKind::Unary { op, expr } => {
                let value = self.expr(expr, env)?;
                if *op == UnaryOp::Neg {
                    format!("std::ops::Neg::neg({value})")
                } else {
                    format!("(!{value})")
                }
            }
            ExprKind::Binary { op, left, right } => {
                let left = self.expr(left, env)?;
                let right = self.expr(right, env)?;
                // Standard i64 operator calls retain native arithmetic and lazy branch
                // execution. Rust's source-level constant-overflow lint cannot see
                // RAL refinements proving an enclosing branch unreachable.
                match op {
                    BinaryOp::Add => format!("std::ops::Add::add({left}, {right})"),
                    BinaryOp::Sub => format!("std::ops::Sub::sub({left}, {right})"),
                    BinaryOp::Mul => format!("std::ops::Mul::mul({left}, {right})"),
                    _ => {
                        let symbol = match op {
                            BinaryOp::Lt => "<",
                            BinaryOp::Le => "<=",
                            BinaryOp::Gt => ">",
                            BinaryOp::Ge => ">=",
                            BinaryOp::Eq => "==",
                            BinaryOp::Ne => "!=",
                            BinaryOp::And => "&&",
                            BinaryOp::Or => "||",
                            _ => unreachable!(),
                        };
                        format!("({left} {symbol} {right})")
                    }
                }
            }
            ExprKind::Call { name, args } => {
                let (index, function) = self
                    .program
                    .functions
                    .iter()
                    .enumerate()
                    .find(|(_, f)| f.name == *name)
                    .ok_or_else(|| format!("unknown function {name} during lowering"))?;
                let args = args
                    .iter()
                    .map(|a| self.value(a, env))
                    .collect::<Result<Vec<_>, _>>()?
                    .join(", ");
                let call = format!("f{index}({args})");
                if function.result == "Bool" {
                    format!("({call} != 0)")
                } else {
                    call
                }
            }
            ExprKind::If { condition, yes, no } => format!(
                "(if {} {{ {} }} else {{ {} }})",
                self.expr(condition, env)?,
                self.expr(yes, env)?,
                self.expr(no, env)?
            ),
            ExprKind::Match { value, arms } => {
                let first = arms.first().ok_or("empty match during lowering")?;
                let sum = self.is_sum(&first.ty)?;
                let mut result = format!("(match {} {{", self.expr(value, env)?);
                for arm in arms {
                    if arm.ty != first.ty {
                        return Err("mixed nominal match patterns during lowering".into());
                    }
                    write!(result, " {}", self.match_arm(arm, env, sum)?).unwrap();
                }
                result.push_str(" _ => unreachable!(\"validated exhaustive match\"), })");
                result
            }
        })
    }
}

pub fn generate(program: &Program) -> Result<String, String> {
    let generator = Generator {
        program,
        next_binding: Cell::new(0),
    };
    let mut output = String::from("// Generated only after RAL verification; native expressions, not an AST interpreter.\n#![allow(unused_parens, unused_variables, unused_imports, dead_code)]\nuse ral_runtime::{Kind, Case, TypedValue, Apply, Check, Field, Rule, Transition, Table, Policy, BigInt, MultiTransition, RowBinding, Route, WireFormat, Queue, Job, WorkEffect, ObjectStore};\n");
    for (index, decl) in program.types.iter().enumerate() {
        if let TypeShape::Record { fields, .. } = &decl.shape {
            let lifetime = if generator.borrowed_type(&decl.name)? {
                "<'a>"
            } else {
                ""
            };
            writeln!(
                output,
                "#[derive(Clone, Copy, PartialEq, Eq)]\nstruct R{index}{lifetime} {{"
            )
            .unwrap();
            for (i, field) in fields.iter().enumerate() {
                writeln!(output, "  f{i}: {},", generator.rust_type(&field.ty)?).unwrap();
            }
            output.push_str("}\n");
        }
        if matches!(decl.shape, TypeShape::Text { .. }) {
            writeln!(
                output,
                "#[derive(Clone, Copy, PartialEq, Eq)]\nstruct S{index}<'a>(&'a str);"
            )
            .unwrap();
        } else if matches!(decl.shape, TypeShape::Bytes { .. }) {
            writeln!(
                output,
                "#[derive(Clone, Copy, PartialEq, Eq)]\nstruct S{index}<'a>(&'a [u8]);"
            )
            .unwrap();
        }
        let cases = match &decl.shape {
            TypeShape::Option(item) => vec![None, Some(item.as_str())],
            TypeShape::Result { ok, err } => vec![Some(ok.as_str()), Some(err.as_str())],
            TypeShape::Variant(cases) => cases.iter().map(|case| case.payload.as_deref()).collect(),
            _ => Vec::new(),
        };
        if !cases.is_empty() {
            let lifetime = if generator.borrowed_type(&decl.name)? {
                "<'a>"
            } else {
                ""
            };
            writeln!(
                output,
                "#[derive(Clone, Copy, PartialEq, Eq)]\nenum U{index}{lifetime} {{"
            )
            .unwrap();
            for (case, payload) in cases.iter().enumerate() {
                if let Some(payload) = payload {
                    writeln!(output, "  C{case}({}),", generator.rust_type(payload)?).unwrap();
                } else {
                    writeln!(output, "  C{case},").unwrap();
                }
            }
            output.push_str("}\n");
        }
    }
    for (index, decl) in program.types.iter().enumerate() {
        let TypeShape::Record { invariants, .. } = &decl.shape else {
            continue;
        };
        if invariants.is_empty() {
            continue;
        }
        let env = BTreeMap::from([(
            "value".to_owned(),
            Binding {
                rust: "record".to_owned(),
                boolean: false,
                ty: decl.name.clone(),
            },
        )]);
        writeln!(output, "fn check_record_{index}(wire: &TypedValue) -> bool {{").unwrap();
        output.push_str(" fn checked(wire: &TypedValue) -> Result<bool, &'static str> {\n");
        writeln!(
            output,
            "  let record = {};",
            generator.decode_typed(&decl.name, "wire")?
        )
        .unwrap();
        let rules = invariants
            .iter()
            .map(|rule| generator.expr(&rule.expr, &env))
            .collect::<Result<Vec<_>, String>>()?;
        writeln!(
            output,
            "  Ok({})",
            rules
                .iter()
                .map(|rule| format!("({rule})"))
                .collect::<Vec<_>>()
                .join(" && ")
        )
        .unwrap();
        output.push_str(" }\n checked(wire).unwrap_or(false)\n}\n");
    }
    for (index, function) in program.functions.iter().enumerate() {
        let env = function
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                (
                    p.name.clone(),
                    Binding {
                        rust: format!("a{i}"),
                        boolean: p.ty == "Bool",
                        ty: p.ty.clone(),
                    },
                )
            })
            .collect();
        let args = function
            .params
            .iter()
            .enumerate()
            .map(|(i, param)| Ok(format!("a{i}: {}", generator.rust_type(&param.ty)?)))
            .collect::<Result<Vec<_>, String>>()?
            .join(", ");
        let result = generator.rust_type(&function.result)?;
        let mut borrowed = generator.borrowed_type(&function.result)?;
        for param in &function.params {
            borrowed |= generator.borrowed_type(&param.ty)?;
        }
        let lifetime = if borrowed { "<'a>" } else { "" };
        let scalar_type = |name: &str| {
            name == "Bool"
                || program
                    .types
                    .iter()
                    .any(|ty| ty.name == name && matches!(&ty.shape, TypeShape::Range { .. } | TypeShape::Enum(_)))
        };
        let scalar = scalar_type(&function.result) && function.params.iter().all(|p| scalar_type(&p.ty));
        if scalar && (!function.requires.is_empty() || !function.ensures.is_empty()) {
            writeln!(output, "fn f{index}{lifetime}({args}) -> {result} {{").unwrap();
            for requirement in &function.requires {
                writeln!(
                    output,
                    "  if !({}) {{ panic!({:?}); }}",
                    generator.expr(&requirement.expr, &env)?,
                    format!(
                        "pure function {} precondition {} failed",
                        function.name, requirement.name
                    )
                )
                .unwrap();
            }
            writeln!(
                output,
                "  let result: i64 = {};",
                generator.value(&function.body, &env)?
            )
            .unwrap();
            let mut post_env = env.clone();
            post_env.insert(
                "result".to_owned(),
                Binding {
                    rust: "result".to_owned(),
                    boolean: function.result == "Bool",
                    ty: function.result.clone(),
                },
            );
            for postcondition in &function.ensures {
                writeln!(
                    output,
                    "  if !({}) {{ panic!({:?}); }}",
                    generator.expr(&postcondition.expr, &post_env)?,
                    format!(
                        "pure function {} postcondition {} failed",
                        function.name, postcondition.name
                    )
                )
                .unwrap();
            }
            output.push_str("  result\n}\n");
        } else {
            writeln!(
                output,
                "fn f{index}{lifetime}({args}) -> {result} {{ {} }}",
                generator.value(&function.body, &env)?
            )
            .unwrap();
        }
    }
    for (index, entry) in program.crypto.iter().enumerate() {
        let result = crate::crypto::infer(program, entry, &entry.body, 0)?;
        let body = crate::crypto::render(program, entry, &entry.body)?;
        let output_kind = match result.class {
            crate::crypto::Class::Public => "Bytes",
            crate::crypto::Class::Bool => "Bool",
            crate::crypto::Class::Secret => return Err("Secret cannot become a public crypto output".into()),
        };
        writeln!(output, "fn crypto_{index}(ctx: &ral_runtime::crypto::Context<'_>, a: &[&[u8]]) -> Result<ral_runtime::crypto::Output, ral_runtime::crypto::Error> {{").unwrap();
        for (i, _) in entry.params.iter().enumerate() {
            writeln!(output, "let a{i} = a[{i}];").unwrap();
        }
        writeln!(output, "Ok(ral_runtime::crypto::Output::{output_kind}({body})) }}").unwrap();
    }
    for (ti, table) in program.tables.iter().enumerate() {
        let typed = generator.typed_table(table)?;
        let row_env: BTreeMap<_, _> = table
            .fields
            .iter()
            .enumerate()
            .map(|(i, f)| {
                (
                    format!("row.{}", f.name),
                    Binding {
                        rust: if typed { format!("r{i}") } else { format!("row[{i}]") },
                        boolean: f.ty == "Bool",
                        ty: f.ty.clone(),
                    },
                )
            })
            .collect();
        for (ri, rule) in table.invariants.iter().enumerate() {
            if typed {
                writeln!(output, "fn rule_{ti}_{ri}(row: &[TypedValue]) -> bool {{").unwrap();
                output.push_str(" fn checked(row: &[TypedValue]) -> Result<bool, &'static str> {\n");
                writeln!(
                    output,
                    "  if row.len() != {} {{ return Err(\"typed invariant arity mismatch\"); }}",
                    table.fields.len()
                )
                .unwrap();
                for (i, field) in table.fields.iter().enumerate() {
                    writeln!(
                        output,
                        "  let r{i} = {};",
                        generator.decode_typed(&field.ty, &format!("&row[{i}]"))?
                    )
                    .unwrap();
                }
                writeln!(output, "  Ok({})", generator.expr(&rule.expr, &row_env)?).unwrap();
                output.push_str(" }\n checked(row).unwrap_or(false)\n}\n");
            } else {
                writeln!(
                    output,
                    "fn rule_{ti}_{ri}(row: &[i64]) -> bool {{ {} }}",
                    generator.expr(&rule.expr, &row_env)?
                )
                .unwrap();
            }
        }
        for (ai, action) in table.transitions.iter().enumerate() {
            let mut env = row_env.clone();
            for (i, param) in action.params.iter().enumerate() {
                env.insert(
                    param.name.clone(),
                    Binding {
                        rust: if typed { format!("a{i}") } else { format!("args[{i}]") },
                        boolean: param.ty == "Bool",
                        ty: param.ty.clone(),
                    },
                );
            }
            if typed {
                writeln!(output, "fn action_{ti}_{ai}(row: &[TypedValue], args: &[TypedValue], out: &mut [TypedValue]) -> Result<(), &'static str> {{").unwrap();
                writeln!(output, " if row.len() != {} || args.len() != {} || out.len() != row.len() {{ return Err(\"typed action arity mismatch\"); }}", table.fields.len(), action.params.len()).unwrap();
                for (i, field) in table.fields.iter().enumerate() {
                    writeln!(
                        output,
                        " let r{i} = {};",
                        generator.decode_typed(&field.ty, &format!("&row[{i}]"))?
                    )
                    .unwrap();
                }
                for (i, field) in action.params.iter().enumerate() {
                    writeln!(
                        output,
                        " let a{i} = {};",
                        generator.decode_typed(&field.ty, &format!("&args[{i}]"))?
                    )
                    .unwrap();
                }
            } else {
                writeln!(
                    output,
                    "fn action_{ti}_{ai}(row: &[i64], args: &[i64], out: &mut [i64]) -> Result<(), &'static str> {{"
                )
                .unwrap();
            }
            for guard in &action.requires {
                writeln!(
                    output,
                    "  if !({}) {{ return Err({:?}); }}",
                    generator.expr(&guard.expr, &env)?,
                    guard.name
                )
                .unwrap();
            }
            for (i, field) in table.fields.iter().enumerate() {
                if let Some(assignment) = action.assignments.iter().find(|a| a.field == field.name) {
                    let value = generator.value(&assignment.value, &env)?;
                    if typed {
                        writeln!(output, "  let next_{i} = {};", generator.to_typed(&field.ty, &value)?).unwrap();
                    } else {
                        writeln!(output, "  let next_{i}: i64 = {value};").unwrap();
                    }
                } else if typed {
                    writeln!(output, "  let next_{i} = row[{i}].clone();").unwrap();
                } else {
                    writeln!(output, "  let next_{i}: i64 = row[{i}];").unwrap();
                }
            }
            for i in 0..table.fields.len() {
                writeln!(output, "  out[{i}] = next_{i};").unwrap();
            }
            output.push_str("  Ok(())\n}\n");
        }
    }
    for (mi, transaction) in program.transactions.iter().enumerate() {
        let mut env = BTreeMap::new();
        for (ri, row) in transaction.rows.iter().enumerate() {
            let table = program
                .tables
                .iter()
                .find(|table| table.name == row.table)
                .ok_or_else(|| format!("unknown table {} during lowering", row.table))?;
            for (fi, field) in table.fields.iter().enumerate() {
                env.insert(
                    format!("{}.{}", row.name, field.name),
                    Binding {
                        rust: format!("rows[{ri}][{fi}]"),
                        boolean: field.ty == "Bool",
                        ty: field.ty.clone(),
                    },
                );
            }
        }
        for (pi, param) in transaction.params.iter().enumerate() {
            env.insert(
                param.name.clone(),
                Binding {
                    rust: format!("args[{pi}]"),
                    boolean: param.ty == "Bool",
                    ty: param.ty.clone(),
                },
            );
        }
        writeln!(
            output,
            "fn multi_{mi}(rows: &[&[i64]], args: &[i64], out: &mut [&mut [i64]]) -> Result<(), &'static str> {{"
        )
        .unwrap();
        for guard in &transaction.requires {
            writeln!(
                output,
                " if !({}) {{ return Err({:?}); }}",
                generator.expr(&guard.expr, &env)?,
                guard.name
            )
            .unwrap();
        }
        for (ri, row) in transaction.rows.iter().enumerate() {
            let table = program.tables.iter().find(|table| table.name == row.table).unwrap();
            for (fi, field) in table.fields.iter().enumerate() {
                let value = if let Some(assignment) = transaction
                    .assignments
                    .iter()
                    .find(|assignment| assignment.row == row.name && assignment.field == field.name)
                {
                    generator.value(&assignment.value, &env)?
                } else {
                    format!("rows[{ri}][{fi}]")
                };
                writeln!(output, " let next_{ri}_{fi}: i64 = {value};").unwrap();
            }
        }
        for (ri, row) in transaction.rows.iter().enumerate() {
            let table = program.tables.iter().find(|table| table.name == row.table).unwrap();
            for fi in 0..table.fields.len() {
                writeln!(output, " out[{ri}][{fi}] = next_{ri}_{fi};").unwrap();
            }
        }
        output.push_str(" Ok(())\n}\n");
    }
    output.push_str("static TABLES: &[Table] = &[\n");
    for (ti, table) in program.tables.iter().enumerate() {
        let owner = table
            .owner
            .as_ref()
            .map(|name| {
                table
                    .fields
                    .iter()
                    .position(|field| field.name == name.as_str())
                    .ok_or_else(|| format!("table {} has unknown ownership field {name}", table.name))
            })
            .transpose()?;
        let tenant = table
            .tenant
            .as_ref()
            .map(|name| {
                table
                    .fields
                    .iter()
                    .position(|field| field.name == name.as_str())
                    .ok_or_else(|| format!("table {} has unknown tenant field {name}", table.name))
            })
            .transpose()?;
        writeln!(
            output,
            "Table {{ name: {:?}, owner: {:?}, tenant: {:?}, policies: &[",
            table.name, owner, tenant
        )
        .unwrap();
        for policy in &table.policies {
            let attribute = policy
                .attribute
                .as_ref()
                .map(|(name, value)| {
                    let index = table
                        .fields
                        .iter()
                        .position(|field| field.name == *name)
                        .ok_or_else(|| format!("unknown policy attribute field {name}"))?;
                    Ok::<_, String>((index, *value))
                })
                .transpose()?;
            writeln!(
                output,
                "Policy {{ action: {:?}, role: {}, attribute: {:?} }},",
                policy.action, policy.role, attribute
            )
            .unwrap();
        }
        output.push_str("], fields: &[\n");
        for field in &table.fields {
            writeln!(output, "{},", generator.field(field)?).unwrap();
        }
        output.push_str("], invariants: &[\n");
        for (ri, rule) in table.invariants.iter().enumerate() {
            writeln!(
                output,
                "Rule {{ name: {:?}, check: Check::{}(rule_{ti}_{ri}) }},",
                rule.name,
                if generator.typed_table(table)? {
                    "Typed"
                } else {
                    "Scalar"
                }
            )
            .unwrap();
        }
        output.push_str("], transitions: &[\n");
        for (ai, action) in table.transitions.iter().enumerate() {
            writeln!(
                output,
                "Transition {{ name: {:?}, keyed: {}, fence: {:?}, params: &[",
                action.name, action.keyed, action.fence
            )
            .unwrap();
            for param in &action.params {
                writeln!(output, "{},", generator.field(param)?).unwrap();
            }
            writeln!(
                output,
                "], apply: Apply::{}(action_{ti}_{ai}) }},",
                if generator.typed_table(table)? {
                    "Typed"
                } else {
                    "Scalar"
                }
            )
            .unwrap();
        }
        output.push_str("] },\n");
    }
    output.push_str("];\nstatic MULTI: &[MultiTransition] = &[\n");
    for (mi, transaction) in program.transactions.iter().enumerate() {
        writeln!(
            output,
            "MultiTransition {{ name: {:?}, keyed: {}, rows: &[",
            transaction.name, transaction.keyed
        )
        .unwrap();
        for row in &transaction.rows {
            let index = program
                .tables
                .iter()
                .position(|table| table.name == row.table)
                .ok_or_else(|| format!("unknown table {} during lowering", row.table))?;
            writeln!(output, "RowBinding {{ name: {:?}, table: {index} }},", row.name).unwrap();
        }
        output.push_str("], params: &[\n");
        for param in &transaction.params {
            writeln!(output, "{},", generator.field(param)?).unwrap();
        }
        writeln!(output, "], apply: multi_{mi} }},").unwrap();
    }
    output.push_str("];\nstatic CATALOG: ral_runtime::relational::Catalog<'static> = ral_runtime::relational::Catalog { tables: &[\n");
    let relational = !program.queries.is_empty()
        || program.tables.iter().any(|table| {
            table.version.is_some()
                || !table.uniques.is_empty()
                || !table.indexes.is_empty()
                || !table.foreign_keys.is_empty()
        });
    if relational {
        for table in &program.tables {
            writeln!(
                output,
                "ral_runtime::relational::TableSchema {{ name: {:?}, version: {}, uniques: &[",
                table.name,
                table.version.unwrap_or(0)
            )
            .unwrap();
            for fields in &table.uniques {
                writeln!(output, "ral_runtime::relational::Key {{ fields: &{:?} }},", fields).unwrap();
            }
            output.push_str("], indexes: &[\n");
            for fields in &table.indexes {
                writeln!(output, "ral_runtime::relational::Key {{ fields: &{:?} }},", fields).unwrap();
            }
            output.push_str("], foreign_keys: &[\n");
            for relation in &table.foreign_keys {
                writeln!(
                    output,
                    "ral_runtime::relational::ForeignKey {{ fields: &{:?}, target: {:?}, target_fields: &{:?} }},",
                    relation.fields, relation.target, relation.target_fields
                )
                .unwrap();
            }
            output.push_str("] },\n");
        }
    }
    output.push_str("] };\nstatic QUERIES: &[ral_runtime::relational::QuerySpec] = &[\n");
    for query in &program.queries {
        let cardinality = match query.cardinality {
            QueryCardinality::Many => "Many",
            QueryCardinality::Optional => "Optional",
            QueryCardinality::One => "One",
        };
        let aggregate = match &query.aggregate {
            None => "None".to_owned(),
            Some(QueryAggregate::Count) => "Some(ral_runtime::relational::QueryAggregate::Count)".to_owned(),
            Some(QueryAggregate::Sum(field)) => {
                format!("Some(ral_runtime::relational::QueryAggregate::Sum({field:?}))")
            }
        };
        writeln!(output, "ral_runtime::relational::QuerySpec {{ name: {:?}, table: {:?}, join: {:?}, filters: &{:?}, project: &{:?}, order: &{:?}, limit: {}, cardinality: ral_runtime::relational::Cardinality::{cardinality}, aggregate: {aggregate} }},",
            query.name, query.table, query.join, query.filters, query.project, query.order, query.limit).unwrap();
    }
    output.push_str("];\nstatic ROUTES: &[Route] = &[\n");
    for route in &program.routes {
        let table = program
            .tables
            .iter()
            .find(|table| table.name == route.table)
            .ok_or_else(|| format!("unknown route table {}", route.table))?;
        let params: &[Field] = if route.method == "GET" {
            &[]
        } else if let Some(name) = &route.transition {
            &table
                .transitions
                .iter()
                .find(|transition| &transition.name == name)
                .ok_or_else(|| format!("unknown route transition {name}"))?
                .params
        } else {
            &table.fields
        };
        let mut schema_id = format!(
            "row:{}|",
            table
                .fields
                .iter()
                .map(|field| Ok(format!("{}:{}:{}", field.name, field.ty, generator.kind(&field.ty)?)))
                .collect::<Result<Vec<String>, String>>()?
                .join("|")
        );
        for param in params {
            write!(schema_id, "{}:{}:{}|", param.name, param.ty, generator.kind(&param.ty)?).unwrap();
        }
        let format = match route.format.as_str() {
            "json" => "Json",
            "form" => "Form",
            "cbor" => "Cbor",
            "multipart" => "Multipart",
            "base64_cbor" => "Base64Cbor",
            other => return Err(format!("unknown wire format {other}")),
        };
        writeln!(output, "Route {{ name: {:?}, table: {:?}, transition: {:?}, method: {:?}, version: {}, schema_id: {:?}, format: WireFormat::{format}, body_limit: {}, stream: {}, body: &[",
            route.name, route.table, route.transition, route.method, route.version, schema_id, route.body_limit, route.stream).unwrap();
        for field in params.iter().filter(|param| {
            !route
                .query
                .iter()
                .chain(route.headers.iter())
                .any(|field| field.name == param.name)
        }) {
            writeln!(output, "{},", generator.field(field)?).unwrap();
        }
        output.push_str("], query: &[\n");
        for field in &route.query {
            writeln!(output, "{},", generator.field(field)?).unwrap();
        }
        output.push_str("], headers: &[\n");
        for field in &route.headers {
            writeln!(output, "{},", generator.field(field)?).unwrap();
        }
        output.push_str("] },\n");
    }
    output.push_str("];\nstatic CLIENTS: &[ral_runtime::ClientSpec] = &[\n");
    for client in &program.clients {
        writeln!(output, "ral_runtime::ClientSpec {{ name: {:?}, host: {:?}, port: {}, timeout_ms: {}, tls: {}, path: {:?}, method: {:?}, readiness_path: {}, allowed_roles: &{:?}, request: &[",
            client.name, client.host, client.port, client.timeout_ms, client.tls, client.path, client.method,
            client.readiness_path.as_ref().map_or_else(|| "None".to_owned(), |path| format!("Some({path:?})")), client.allowed_roles).unwrap();
        for field in &client.request {
            writeln!(output, "{},", generator.field(field)?).unwrap();
        }
        output.push_str("], response: &[\n");
        for field in &client.response {
            writeln!(output, "{},", generator.field(field)?).unwrap();
        }
        output.push_str("] },\n");
    }
    output.push_str("];\nstatic STORES: &[ObjectStore] = &[\n");
    for store in &program.stores {
        writeln!(
            output,
            "ObjectStore {{ name: {:?}, max_bytes: {}, quota_bytes: {}, read_roles: &{:?}, write_roles: &{:?} }},",
            store.name, store.max_bytes, store.quota_bytes, store.read_roles, store.write_roles
        )
        .unwrap();
    }
    output.push_str("];\nstatic QUEUES: &[Queue] = &[\n");
    for queue in &program.queues {
        let table = program
            .tables
            .iter()
            .position(|table| table.name == queue.table)
            .ok_or_else(|| format!("unknown queue table {} during lowering", queue.table))?;
        let transition = program.tables[table]
            .transitions
            .iter()
            .position(|action| action.name == queue.effect)
            .ok_or_else(|| format!("unknown queue effect {} during lowering", queue.effect))?;
        let field = Field {
            name: "payload".to_owned(),
            ty: queue.message.clone(),
            line: queue.line,
        };
        writeln!(output, "Queue {{ name: {:?}, payload: {}, version: {}i64, max_attempts: {}i64, effect: WorkEffect {{ table: {table}, transition: {transition}, audited: {} }} }},",
            queue.name, generator.field(&field)?, queue.version, queue.attempts, program.tables[table].audit).unwrap();
    }
    output.push_str("];\nstatic JOBS: &[Job] = &[\n");
    for job in &program.jobs {
        let table = program
            .tables
            .iter()
            .position(|table| table.name == job.table)
            .ok_or_else(|| format!("unknown job table {} during lowering", job.table))?;
        let effect = program.tables[table]
            .transitions
            .iter()
            .position(|action| action.name == job.effect)
            .ok_or_else(|| format!("unknown job effect {} during lowering", job.effect))?;
        let compensation = job
            .compensate
            .as_ref()
            .map(|name| {
                program.tables[table]
                    .transitions
                    .iter()
                    .position(|action| action.name == *name)
                    .ok_or_else(|| format!("unknown job compensation {name} during lowering"))
            })
            .transpose()?;
        let field = Field {
            name: "checkpoint".to_owned(),
            ty: job.checkpoint.clone(),
            line: job.line,
        };
        let audited = program.tables[table].audit;
        let compensation = compensation.map_or_else(
            || "None".to_owned(),
            |transition| format!("Some(WorkEffect {{ table: {table}, transition: {transition}, audited: {audited} }})"),
        );
        writeln!(output, "Job {{ name: {:?}, checkpoint: {}, max_attempts: {}i64, period_ms: {:?}, effect: WorkEffect {{ table: {table}, transition: {effect}, audited: {audited} }}, compensation: {compensation} }},",
            job.name, generator.field(&field)?, job.attempts, job.period_ms).unwrap();
    }
    output.push_str("];\nstatic COORDINATORS: &[ral_runtime::coordination::Descriptor] = &[\n");
    for coordinator in &program.coordinators {
        writeln!(
            output,
            "ral_runtime::coordination::Descriptor {{ name: {:?}, allowed_roles: &{:?} }},",
            coordinator.name, coordinator.allowed_roles
        )
        .unwrap();
    }
    output.push_str("];\nstatic EVOLUTIONS: &[ral_runtime::evolution::Evolution] = &[\n");
    for evolution in &program.evolutions {
        let previous_field = |name: &str| {
            evolution
                .previous
                .iter()
                .position(|field| field.name == name)
                .ok_or_else(|| format!("unknown previous field {name} during lowering"))
        };
        let previous_owner = evolution.previous_owner.as_deref().map(previous_field).transpose()?;
        let previous_tenant = evolution.previous_tenant.as_deref().map(previous_field).transpose()?;
        writeln!(output, "ral_runtime::evolution::Evolution {{ table: {:?}, previous_owner: {:?}, previous_tenant: {:?}, previous_version: {:?}, previous: &[",
            evolution.table, previous_owner, previous_tenant, evolution.previous_version).unwrap();
        for field in &evolution.previous {
            writeln!(output, "{},", generator.field(field)?).unwrap();
        }
        output.push_str("], previous_policies: &[\n");
        for policy in &evolution.previous_policies {
            let attr = policy
                .attribute
                .as_ref()
                .map(|(name, value)| previous_field(name).map(|slot| format!("Some(({slot}, {value}))")))
                .transpose()?
                .unwrap_or_else(|| "None".into());
            writeln!(
                output,
                "Policy {{ action: {:?}, role: {}, attribute: {attr} }},",
                policy.action, policy.role
            )
            .unwrap();
        }
        output.push_str("], previous_uniques: &[\n");
        for fields in &evolution.previous_uniques {
            writeln!(output, "ral_runtime::relational::Key {{ fields: &{:?} }},", fields).unwrap();
        }
        output.push_str("], previous_indexes: &[\n");
        for fields in &evolution.previous_indexes {
            writeln!(output, "ral_runtime::relational::Key {{ fields: &{:?} }},", fields).unwrap();
        }
        output.push_str("], previous_foreign_keys: &[\n");
        for fk in &evolution.previous_foreign_keys {
            writeln!(
                output,
                "ral_runtime::relational::ForeignKey {{ fields: &{:?}, target: {:?}, target_fields: &{:?} }},",
                fk.fields, fk.target, fk.target_fields
            )
            .unwrap();
        }
        output.push_str("], mappings: &[\n");
        let table = program
            .tables
            .iter()
            .find(|table| table.name == evolution.table)
            .ok_or_else(|| "unknown evolution target during lowering".to_owned())?;
        for mapping in &evolution.mappings {
            let source = evolution
                .previous
                .iter()
                .position(|field| field.name == mapping.source)
                .ok_or_else(|| "unknown previous field during lowering".to_owned())?;
            let target = table
                .fields
                .iter()
                .position(|field| field.name == mapping.target)
                .ok_or_else(|| "unknown target field during lowering".to_owned())?;
            let cases = if let Some(cases) = &mapping.cases {
                let target_type = program
                    .types
                    .iter()
                    .find(|ty| ty.name == table.fields[target].ty)
                    .ok_or_else(|| "unknown target enum during lowering".to_owned())?;
                let TypeShape::Enum(variants) = &target_type.shape else {
                    return Err("non-enum conversion during lowering".into());
                };
                let ordinals = cases
                    .iter()
                    .map(|(_, after)| {
                        variants
                            .iter()
                            .position(|name| name == after)
                            .map(|index| format!("{index}i64"))
                            .ok_or_else(|| "unknown mapped enum case during lowering".to_owned())
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                format!("&[{}]", ordinals.join(", "))
            } else {
                "&[]".to_owned()
            };
            writeln!(
                output,
                "ral_runtime::evolution::Mapping {{ source: {source}, target: {target}, enum_cases: {cases} }},"
            )
            .unwrap();
        }
        output.push_str("] },\n");
    }
    output.push_str("];\nstatic RETENTIONS: &[ral_runtime::evolution::Retention] = &[\n");
    for policy in &program.retentions {
        let table = program
            .tables
            .iter()
            .find(|table| table.name == policy.table)
            .ok_or_else(|| "unknown retention table during lowering".to_owned())?;
        let expires = table
            .fields
            .iter()
            .position(|field| field.name == policy.expires)
            .ok_or_else(|| "unknown expiry field during lowering".to_owned())?;
        let hold = table
            .fields
            .iter()
            .position(|field| field.name == policy.hold)
            .ok_or_else(|| "unknown hold field during lowering".to_owned())?;
        writeln!(
            output,
            "ral_runtime::evolution::Retention {{ table: {:?}, expires: {expires}, hold: {hold} }},",
            policy.table
        )
        .unwrap();
    }
    output.push_str("];\nstatic OBSERVED: &[ral_runtime::observability::ObservedTable] = &[\n");
    for table in &program.tables {
        writeln!(
            output,
            "ral_runtime::observability::ObservedTable {{ table: {:?}, events: {}, audit: {} }},",
            table.name, table.observe, table.audit
        )
        .unwrap();
    }
    output.push_str("];\nstatic CRYPTO: &[ral_runtime::crypto::CryptoSpec] = &[\n");
    for (index, entry) in program.crypto.iter().enumerate() {
        let max = entry
            .params
            .iter()
            .map(|param| {
                program
                    .types
                    .iter()
                    .find(|ty| ty.name == param.ty)
                    .and_then(|ty| match &ty.shape {
                        TypeShape::Bytes { max_bytes } => Some(*max_bytes),
                        _ => None,
                    })
                    .ok_or_else(|| format!("crypto input {} is not Bytes", param.name))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let result_max = if entry.result == "Bool" {
            0
        } else {
            program
                .types
                .iter()
                .find(|ty| ty.name == entry.result)
                .and_then(|ty| match &ty.shape {
                    TypeShape::Bytes { max_bytes } => Some(*max_bytes),
                    _ => None,
                })
                .ok_or("crypto output is not Bytes or Bool")?
        };
        writeln!(
            output,
            "ral_runtime::crypto::CryptoSpec {{ name: {:?}, roles: &{:?}, input_fields: &[",
            entry.name, entry.roles
        )
        .unwrap();
        for param in &entry.params {
            writeln!(output, "{},", generator.field(param)?).unwrap();
        }
        writeln!(
            output,
            "], input_max: &{:?}, output_max: {result_max}, apply: crypto_{index} }},",
            max
        )
        .unwrap();
    }
    output.push_str("];\nstatic APPLICATION: ral_runtime::Application = ral_runtime::Application {\n    tables: TABLES, catalog: &CATALOG, queries: QUERIES, multi: MULTI, routes: ROUTES, clients: CLIENTS,\n    stores: STORES, queues: QUEUES, jobs: JOBS, coordinators: COORDINATORS, crypto: CRYPTO,\n    evolutions: EVOLUTIONS, retentions: RETENTIONS, observed: OBSERVED,\n};\n");
    if !program.streams.is_empty() {
        output.push_str(
            r#"
mod __ral_alloc {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    pub static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);
    static LIVE: AtomicUsize = AtomicUsize::new(0);
    pub static PEAK: AtomicUsize = AtomicUsize::new(0);
    pub struct Measured;
    unsafe impl GlobalAlloc for Measured {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let ptr = System.alloc(layout);
            if !ptr.is_null() { record(layout.size()); }
            ptr
        }
        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            let ptr = System.alloc_zeroed(layout);
            if !ptr.is_null() { record(layout.size()); }
            ptr
        }
        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            LIVE.fetch_sub(layout.size(), Relaxed);
            System.dealloc(ptr, layout);
        }
        unsafe fn realloc(&self, ptr: *mut u8, old: Layout, new: usize) -> *mut u8 {
            let result = System.realloc(ptr, old, new);
            if !result.is_null() {
                LIVE.fetch_sub(old.size(), Relaxed);
                record(new);
            }
            result
        }
    }
    fn record(size: usize) {
        ALLOCATIONS.fetch_add(1, Relaxed);
        let live = LIVE.fetch_add(size, Relaxed) + size;
        PEAK.fetch_max(live, Relaxed);
    }
}
#[global_allocator]
static __RAL_ALLOCATOR: __ral_alloc::Measured = __ral_alloc::Measured;
"#,
        );
        output.push_str(r#"
fn __ral_transfer(args: &[String]) -> Result<(), String> {
    let stdout_transfer = args.get(1).is_some_and(|value| value == "transfer-stdout");
    if !(stdout_transfer && args.len() == 4 || !stdout_transfer && (args.len() == 5 || args.len() == 6)) {
        return Err("usage: BINARY transfer STREAM INPUT NEW_OUTPUT [CANCEL_AFTER_ACCEPTED_BYTES] | BINARY transfer-stdout STREAM INPUT".into());
    }
    let (capacity, has_borrow, cancel_before_work, close_before_move) = match args[2].as_str() {
"#);
        for stream in &program.streams {
            let borrowed = stream.steps.iter().any(|step| step.kind == StreamStepKind::Borrow);
            let cancelled = stream.steps.iter().any(|step| step.kind == StreamStepKind::Cancel);
            let closed = stream.steps.iter().any(|step| step.kind == StreamStepKind::Close);
            writeln!(
                output,
                "        {:?} => ({}usize, {borrowed}, {cancelled}, {closed}),",
                stream.name, stream.capacity
            )
            .unwrap();
        }
        output.push_str(r#"        _ => return Err("unknown stream declaration".into()),
    };
    let requested_cancel_after = args.get(5).map(|value| value.parse::<u64>()
        .map_err(|_| "invalid cancellation byte count".to_string())).transpose()?;
    let cancel_after = if cancel_before_work { Some(0) } else { requested_cancel_after };
    let input = std::fs::File::open(&args[3]).map_err(|e| format!("input: {e}"))?;
    // New output only: a rejected invocation cannot truncate a previous file
    // or inadvertently overwrite the input through a hard link or symlink.
    let output: Box<dyn std::io::Write + Send> = if stdout_transfer {
        Box::new(std::io::stdout())
    } else {
        Box::new(std::fs::OpenOptions::new().write(true).create_new(true)
            .open(&args[4]).map_err(|e| format!("new output: {e}"))?)
    };
    let allocations_before = __ral_alloc::ALLOCATIONS.load(std::sync::atomic::Ordering::Relaxed);
    let transfer = ral_runtime::stream::OwnedTransfer::new(input, output, capacity)
        .map_err(|e| format!("stream allocation: {e}"))?;
    if has_borrow {
        // The RAL `borrow transfer as view; release view;` pair is lexical:
        // this &[u8] cannot be carried into the worker after moving transfer.
        let view = transfer.pending();
        let _ = view.len();
    }
    if close_before_move {
        let counts = transfer.cancel();
        return Err(format!("stream closed before transfer (read {}, accepted {})",
            counts.read, counts.accepted));
    }
    let request = ral_runtime::scope::RequestScope::new(
        std::time::Duration::from_secs(300), "ral-transfer".to_owned());
    let response = request.transfer_to_response().map_err(|e| format!("scope transfer: {e:?}"))?;
    let worker = transfer.spawn_with_scope(response, cancel_after)
        .map_err(|e| format!("stream worker spawn: {e}"))?;
    // Explicitly transferring the post-request resource owner means dropping
    // the request scope must not cancel accepted response/worker I/O.
    drop(request);
    let (outcome, same_owner_buffer) = worker.join_measured().map_err(|e| e.to_string())?;
    let counts = outcome.map_err(|e| e.to_string())?;
    if stdout_transfer { return Ok(()); }
    println!("read={} accepted={} completed=true owner_buffer_address_preserved={} allocations={} process_peak_live_heap_bytes={}",
        counts.read, counts.accepted, same_owner_buffer,
        __ral_alloc::ALLOCATIONS.load(std::sync::atomic::Ordering::Relaxed) - allocations_before,
        __ral_alloc::PEAK.load(std::sync::atomic::Ordering::Relaxed));
    Ok(())
}
"#);
    }
    if !program.collections.is_empty() {
        output.push_str(
            r#"
fn __ral_collect(args: &[String]) -> Result<(), String> {
    if !(args.len() == 4 || args.len() == 5) {
        return Err("usage: BINARY collect COLLECTION JSON_INPUT [JSON_RIGHT_MAP]".into());
    }
    use ral_runtime::collection::{Spec, Kind, Op};
    let spec = match args[2].as_str() {
"#,
        );
        for collection in &program.collections {
            let range = |name: &str| -> Result<(i64, i64), String> {
                let decl = program
                    .types
                    .iter()
                    .find(|t| t.name == name)
                    .ok_or_else(|| format!("unknown collection element type {name} during lowering"))?;
                match &decl.shape {
                    TypeShape::Range { min, max } => Ok((*min, *max)),
                    _ => Err(format!("unsupported collection element type {name} during lowering")),
                }
            };
            let key = range(&collection.key)?;
            let value = collection.value.as_ref().map(|name| range(name)).transpose()?;
            writeln!(output, "        {:?} => Spec {{ kind: Kind::{:?}, op: Op::{:?}, key: ({:?}, {:?}), value: {:?}, capacity: {}, args: &{:?} }},",
                collection.name, collection.kind, collection.op, key.0, key.1, value, collection.capacity, collection.args).unwrap();
        }
        output.push_str(
            r#"        _ => return Err("unknown collection declaration".into()),
    };
    ral_runtime::collection::run(&spec, &args[3], args.get(4).map(String::as_str))
}
"#,
        );
    }
    let has_collection_value = program
        .types
        .iter()
        .any(|ty| matches!(ty.shape, TypeShape::Collection { .. }));
    let pure_collections = program
        .functions
        .iter()
        .enumerate()
        .filter(|(_, function)| {
            has_collection_value
                && function.params.is_empty()
                && program.types.iter().any(|decl| {
                    decl.name == function.result
                        && match &decl.shape {
                            TypeShape::Collection { .. } | TypeShape::Range { .. } => true,
                            TypeShape::Option(payload) => program.types.iter().any(|ty| {
                                ty.name == *payload && matches!(ty.shape, TypeShape::Range { .. } | TypeShape::Enum(_))
                            }),
                            _ => false,
                        }
                })
        })
        .collect::<Vec<_>>();
    if !pure_collections.is_empty() {
        output.push_str(
            "fn __ral_evaluate(args: &[String]) -> Result<(), String> {\n\
            if args.len() != 3 { return Err(\"usage: BINARY evaluate PURE_FUNCTION\".into()); }\n\
            match args[2].as_str() {\n",
        );
        for (index, function) in &pure_collections {
            let result = program
                .types
                .iter()
                .find(|decl| decl.name == function.result)
                .ok_or_else(|| format!("unknown pure collection result {}", function.result))?;
            if let TypeShape::Option(_) = &result.shape {
                let type_index = program
                    .types
                    .iter()
                    .position(|decl| decl.name == function.result)
                    .ok_or_else(|| format!("unknown option result {}", function.result))?;
                writeln!(output, "{:?} => {{ let encoded = match f{index}() {{ U{type_index}::C0 => (0i64, 0i64), U{type_index}::C1(value) => (1i64, value) }}; ral_runtime::collection::emit_pure(&encoded) }},", function.name).unwrap();
            } else {
                writeln!(
                    output,
                    "{:?} => ral_runtime::collection::emit_pure(&f{index}()),",
                    function.name
                )
                .unwrap();
            }
        }
        output.push_str("_ => Err(\"unknown zero-argument pure function\".into()),\n}\n}\n");
    }
    output.push_str("fn main() { let args: Vec<String> = std::env::args().collect(); ");
    if !program.streams.is_empty() {
        output.push_str("if args.get(1).is_some_and(|a| a == \"transfer\") { if let Err(error) = __ral_transfer(&args) { eprintln!(\"{error}\"); std::process::exit(1); } return; } ");
        output.push_str("if args.get(1).is_some_and(|a| a == \"transfer-stdout\") { if let Err(error) = __ral_transfer(&args) { eprintln!(\"{error}\"); std::process::exit(1); } return; } ");
    }
    if !program.collections.is_empty() {
        output.push_str("if args.get(1).is_some_and(|a| a == \"collect\") { if let Err(error) = __ral_collect(&args) { eprintln!(\"{error}\"); std::process::exit(1); } return; } ");
    }
    if !pure_collections.is_empty() {
        output.push_str("if args.get(1).is_some_and(|a| a == \"evaluate\") { if let Err(error) = __ral_evaluate(&args) { eprintln!(\"{error}\"); std::process::exit(1); } return; } ");
    }
    output.push_str("if let Err(error) = ral_runtime::run_application(&APPLICATION) { eprintln!(\"{error}\"); std::process::exit(1); } }\n");
    Ok(output)
}
