mod proof_native;

use super::parser::{Expr, Module, Stmt, Ty, VariantCases};
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

#[derive(Clone)]
struct Local {
    ty: Ty,
    live: bool,
    borrowed: bool,
    mutable: bool,
    moved_fields: HashSet<String>,
}
struct Value {
    ty: Ty,
    code: String,
    borrowed: bool,
}
struct Context<'a> {
    modules: &'a [Module],
    module: &'a Module,
    locals: HashMap<String, Local>,
    calls: HashSet<String>,
    trace: Option<proof_native::Trace>,
    loops: Vec<Option<String>>,
    next_loop: usize,
}
fn id(name: &str) -> String {
    name.replace('.', "__")
}
fn module_by<'a>(modules: &'a [Module], name: &str) -> Result<&'a Module, String> {
    modules
        .iter()
        .find(|m| m.name == name)
        .ok_or_else(|| format!("unknown module {name}"))
}
fn qualified(module: &Module, name: &str) -> String {
    if name.contains('.') {
        name.to_owned()
    } else {
        format!("{}.{}", module.name, name)
    }
}
fn ty(module: &Module, modules: &[Module], t: &Ty) -> Result<Ty, String> {
    Ok(match t {
        Ty::Int | Ty::Bool | Ty::Bytes | Ty::Process => t.clone(),
        Ty::Seq(x) => Ty::Seq(Box::new(ty(module, modules, x)?)),
        Ty::Option(x) => Ty::Option(Box::new(ty(module, modules, x)?)),
        Ty::Result(x, y) => Ty::Result(Box::new(ty(module, modules, x)?), Box::new(ty(module, modules, y)?)),
        Ty::Named(n) => {
            let full = qualified(module, n);
            let (owner, basename) = full.split_once('.').ok_or("invalid type name")?;
            let target = module_by(modules, owner)?;
            if owner != module.name
                && (!module.imports.iter().any(|s| {
                    s.rsplit('/')
                        .next()
                        .is_some_and(|n| n.eq_ignore_ascii_case(&format!("{owner}.ral")))
                }) || !target.public_types.contains(basename))
            {
                return Err(format!("private or unimported type {full}"));
            }
            if !target.records.iter().any(|(x, _)| x == basename) && !target.variants.iter().any(|(x, _)| x == basename)
            {
                return Err(format!("unknown type {full}"));
            }
            Ty::Named(full)
        }
    })
}
fn rust_type(t: &Ty) -> String {
    match t {
        Ty::Int => "i64".into(),
        Ty::Bool => "bool".into(),
        Ty::Bytes => "host::Buffer<u8>".into(),
        Ty::Process => "host::Process".into(),
        Ty::Seq(t) => format!("host::Buffer<{}>", rust_type(t)),
        Ty::Option(t) => format!("Option<{}>", rust_type(t)),
        Ty::Result(a, b) => format!("Result<{},{}>", rust_type(a), rust_type(b)),
        Ty::Named(n) => {
            let (m, t) = n.split_once('.').expect("qualified type");
            format!("crate::m_{}::t_{}", id(m), id(t))
        }
    }
}
fn borrowed_bytes(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 5 + 18);
    out.push_str("(&[");
    for (index, byte) in bytes.iter().enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        write!(&mut out, "{byte}").expect("writing to String");
        if index == 0 {
            out.push_str("u8");
        }
    }
    out.push_str("] as &[u8])");
    out
}
fn scalar(t: &Ty) -> bool {
    matches!(t, Ty::Int | Ty::Bool)
}
fn same(actual: &Ty, expected: &Ty) -> Result<(), String> {
    if actual == expected {
        Ok(())
    } else {
        Err(format!("type mismatch: expected {expected:?}, found {actual:?}"))
    }
}
fn record<'a>(modules: &'a [Module], name: &str) -> Option<(&'a Module, &'a Vec<(String, Ty)>)> {
    let (m, n) = name.split_once('.')?;
    let module = modules.iter().find(|x| x.name == m)?;
    module.records.iter().find(|(x, _)| x == n).map(|(_, v)| (module, v))
}
fn variant<'a>(modules: &'a [Module], name: &str) -> Option<(&'a Module, &'a VariantCases)> {
    let (m, n) = name.split_once('.')?;
    let module = modules.iter().find(|x| x.name == m)?;
    module.variants.iter().find(|(x, _)| x == n).map(|(_, v)| (module, v))
}
fn local_path(e: &Expr) -> Option<(&str, Vec<&str>)> {
    match e {
        Expr::Name(n) => Some((n, Vec::new())),
        Expr::Field(base, field) => {
            let (n, mut path) = local_path(base)?;
            path.push(field);
            Some((n, path))
        }
        Expr::Case(base, member, None) => Some((base, vec![member])),
        _ => None,
    }
}
fn paths_overlap(a: &str, b: &str) -> bool {
    a == b
        || a.strip_prefix(b).is_some_and(|rest| rest.starts_with('.'))
        || b.strip_prefix(a).is_some_and(|rest| rest.starts_with('.'))
}
impl<'a> Context<'a> {
    fn type_of(&self, t: &Ty) -> Result<Ty, String> {
        ty(self.module, self.modules, t)
    }
    fn eval(&mut self, e: &Expr, borrow: bool) -> Result<Value, String> {
        use Expr::*;
        match e {
            Int(n) => Ok(Value {
                ty: Ty::Int,
                code: if *n == i64::MIN {
                    "i64::MIN".into()
                } else {
                    format!("{n}i64")
                },
                borrowed: false,
            }),
            Bool(b) => Ok(Value {
                ty: Ty::Bool,
                code: b.to_string(),
                borrowed: false,
            }),
            Borrow(..) => Err("borrow syntax is only permitted as a call argument".into()),
            Text(b) => Ok(Value {
                ty: Ty::Bytes,
                code: if borrow {
                    borrowed_bytes(b)
                } else {
                    format!("host::literal(&{:?})?", b)
                },
                borrowed: borrow,
            }),
            Name(n) => {
                let v = self.locals.get_mut(n).ok_or_else(|| format!("unknown variable {n}"))?;
                if !v.live || !v.moved_fields.is_empty() {
                    return Err(format!("use after move: {n}"));
                }
                if v.borrowed && !scalar(&v.ty) && !borrow {
                    return Err(format!("cannot move borrowed variable {n}"));
                }
                let code = if v.borrowed && scalar(&v.ty) {
                    format!("*v_{n}")
                } else {
                    format!("v_{n}")
                };
                let borrowed = v.borrowed && !scalar(&v.ty);
                if !borrow && !scalar(&v.ty) && !borrowed {
                    v.live = false;
                }
                Ok(Value {
                    ty: v.ty.clone(),
                    code,
                    borrowed,
                })
            }
            Case(base, member, payload) => {
                if self.locals.contains_key(base) && payload.is_none() {
                    let base = Name(base.clone());
                    return self.field(&base, member, borrow);
                }
                let full = qualified(self.module, base);
                self.variant_case(&full, member, payload.as_deref())
            }
            Field(base, field) => self.field(base, field, borrow),
            Record(name, fields) => {
                let full = qualified(self.module, name);
                let (owner, decl) = record(self.modules, &full).ok_or_else(|| format!("unknown record {full}"))?;
                if owner.name != self.module.name
                    && (!self.module.imports.iter().any(|s| {
                        s.rsplit('/')
                            .next()
                            .is_some_and(|n| n.eq_ignore_ascii_case(&format!("{}.ral", owner.name)))
                    }) || !owner.public_types.contains(name.rsplit('.').next().unwrap()))
                {
                    return Err(format!("private or unimported type {full}"));
                }
                let expected = decl
                    .iter()
                    .map(|(field, t)| Ok((field.clone(), ty(owner, self.modules, t)?)))
                    .collect::<Result<HashMap<_, _>, String>>()?;
                if fields.len() != expected.len() {
                    return Err(format!("missing or duplicate fields for {full}"));
                }
                let mut seen = HashSet::new();
                let mut parts = Vec::new();
                for (name, expr) in fields {
                    let ft = expected.get(name).ok_or_else(|| format!("unknown field {name}"))?;
                    if !seen.insert(name) {
                        return Err(format!("duplicate field {name}"));
                    }
                    let value = self.eval(expr, false)?;
                    same(&value.ty, ft)?;
                    if value.borrowed {
                        return Err("cannot store borrowed field".into());
                    }
                    parts.push(format!("f_{name}: {}", value.code));
                }
                Ok(Value {
                    ty: Ty::Named(full.clone()),
                    code: format!("{} {{ {} }}", rust_type(&Ty::Named(full)), parts.join(", ")),
                    borrowed: false,
                })
            }
            Unary(op, x) => {
                let v = self.eval(x, false)?;
                let (t, code) = match op.as_str() {
                    "-" => {
                        same(&v.ty, &Ty::Int)?;
                        (Ty::Int, format!("host::neg({})?", v.code))
                    }
                    "!" => {
                        same(&v.ty, &Ty::Bool)?;
                        (Ty::Bool, format!("(!{})", v.code))
                    }
                    _ => return Err("unknown unary operator".into()),
                };
                Ok(Value {
                    ty: t,
                    code,
                    borrowed: false,
                })
            }
            Binary(op, l, r) => {
                let a = self.eval(l, false)?;
                let b = self.eval(r, false)?;
                let code;
                let t;
                match op.as_str() {
                    "+" | "-" | "*" | "/" | "%" => {
                        same(&a.ty, &Ty::Int)?;
                        same(&b.ty, &Ty::Int)?;
                        t = Ty::Int;
                        let f = match op.as_str() {
                            "+" => "add",
                            "-" => "sub",
                            "*" => "mul",
                            "/" => "div",
                            _ => "rem",
                        };
                        code = format!("host::{f}({}, {})?", a.code, b.code);
                    }
                    "&&" | "||" => {
                        same(&a.ty, &Ty::Bool)?;
                        same(&b.ty, &Ty::Bool)?;
                        t = Ty::Bool;
                        code = format!("({} {op} {})", a.code, b.code);
                    }
                    "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                        same(&a.ty, &b.ty)?;
                        if !scalar(&a.ty) {
                            return Err("comparison requires Int or Bool (use equal for Bytes)".into());
                        }
                        if a.ty == Ty::Bool && !matches!(op.as_str(), "==" | "!=") {
                            return Err("boolean ordering is not defined".into());
                        }
                        t = Ty::Bool;
                        code = format!("({} {op} {})", a.code, b.code);
                    }
                    _ => return Err("unknown binary operator".into()),
                }
                Ok(Value {
                    ty: t,
                    code,
                    borrowed: false,
                })
            }
            Call(name, args, actual, line) => self.call(name, args, actual, *line),
        }
    }
    fn field(&mut self, base: &Expr, field: &str, borrow: bool) -> Result<Value, String> {
        if let Some((n, mut parts)) = local_path(base) {
            if self.locals.contains_key(n) {
                parts.push(field);
                let path = parts.join(".");
                let local = self.locals.get(n).unwrap();
                if !local.live || local.moved_fields.iter().any(|moved| paths_overlap(moved, &path)) {
                    return Err(format!("use after move: {n}.{path}"));
                }
                let mut field_ty = local.ty.clone();
                for part in &parts {
                    field_ty = match &field_ty {
                        Ty::Process => match *part {
                            "status" => Ty::Int,
                            "stdout" | "stderr" => Ty::Bytes,
                            _ => return Err(format!("unknown Process field {part}")),
                        },
                        Ty::Named(full) => {
                            let (owner, decl) = record(self.modules, full).ok_or("field access requires record")?;
                            let (_, t) = decl
                                .iter()
                                .find(|(name, _)| name == part)
                                .ok_or_else(|| format!("unknown field {part}"))?;
                            ty(owner, self.modules, t)?
                        }
                        _ => return Err("field access requires record".into()),
                    };
                }
                if !scalar(&field_ty) && !borrow {
                    if local.borrowed {
                        return Err("cannot move borrowed record field".into());
                    }
                    self.locals.get_mut(n).unwrap().moved_fields.insert(path);
                }
                let code = format!("v_{n}{}", parts.iter().map(|p| format!(".f_{p}")).collect::<String>());
                let borrowed = !scalar(&field_ty) && borrow;
                return Ok(Value {
                    ty: field_ty,
                    code: if borrowed { format!("&({code})") } else { code },
                    borrowed,
                });
            }
        }
        let v = self.eval(base, true)?;
        let field_ty = match &v.ty {
            Ty::Process => match field {
                "status" => Ty::Int,
                "stdout" | "stderr" => Ty::Bytes,
                _ => return Err(format!("unknown Process field {field}")),
            },
            Ty::Named(full) => {
                let (owner, decl) = record(self.modules, full).ok_or("field access requires record")?;
                let (_, t) = decl
                    .iter()
                    .find(|(name, _)| name == field)
                    .ok_or_else(|| format!("unknown field {field}"))?;
                ty(owner, self.modules, t)?
            }
            _ => return Err("field access requires record".into()),
        };
        if !scalar(&field_ty) && !borrow {
            return Err("cannot move non-scalar field from borrowed or temporary record".into());
        }
        let borrowed = !scalar(&field_ty) && borrow;
        let code = if borrowed {
            format!("&({}).f_{field}", v.code)
        } else {
            format!("({}).f_{field}", v.code)
        };
        Ok(Value {
            ty: field_ty,
            code,
            borrowed,
        })
    }
    fn variant_case(&mut self, full: &str, member: &str, payload: Option<&Expr>) -> Result<Value, String> {
        let (owner, decl) = variant(self.modules, full).ok_or_else(|| format!("unknown variant {full}"))?;
        if owner.name != self.module.name
            && (!self.module.imports.iter().any(|s| {
                s.rsplit('/')
                    .next()
                    .is_some_and(|n| n.eq_ignore_ascii_case(&format!("{}.ral", owner.name)))
            }) || !owner.public_types.contains(full.rsplit('.').next().unwrap()))
        {
            return Err(format!("private or unimported variant {full}"));
        }
        let case_ty = decl
            .iter()
            .find(|(name, _)| name == member)
            .ok_or_else(|| format!("unknown case {member}"))?
            .1
            .as_ref()
            .map(|t| ty(owner, self.modules, t))
            .transpose()?;
        let code = match (case_ty, payload) {
            (None, None) => format!("{}::c_{member}", rust_type(&Ty::Named(full.into()))),
            (Some(t), Some(e)) => {
                let v = self.eval(e, false)?;
                same(&v.ty, &t)?;
                if v.borrowed {
                    return Err("cannot store borrowed payload".into());
                }
                format!("{}::c_{member}({})", rust_type(&Ty::Named(full.into())), v.code)
            }
            _ => return Err("case payload arity mismatch".into()),
        };
        Ok(Value {
            ty: Ty::Named(full.into()),
            code,
            borrowed: false,
        })
    }
    fn borrow_arg(&mut self, expr: &Expr, mode: u8, expected: &Ty) -> Result<String, String> {
        if mode == 1 && !matches!(expr, Expr::Borrow(..)) {
            let value = self.eval(expr, true)?;
            same(&value.ty, expected)?;
            if !value.borrowed {
                return Err("owned argument requires explicit & immutable borrow".into());
            }
            return Ok(value.code);
        }
        if mode == 2 {
            if let Expr::Name(n) = expr {
                if let Some(local) = self.locals.get(n) {
                    if local.borrowed && local.mutable && local.live && local.moved_fields.is_empty() {
                        same(&local.ty, expected)?;
                        return Ok(format!("&mut *v_{n}"));
                    }
                }
            }
        }
        let Expr::Borrow(mut_requested, inner) = expr else {
            return Err("borrowed parameter requires explicit & or &mut argument".into());
        };
        if *mut_requested != (mode == 2) {
            return Err("borrow mode mismatch".into());
        }
        if mode == 2 {
            match inner.as_ref() {
                Expr::Name(n) => {
                    let local = self.locals.get(n).ok_or_else(|| format!("unknown variable {n}"))?;
                    if !local.live || !local.moved_fields.is_empty() || (local.borrowed && !local.mutable) {
                        return Err("exclusive borrow of unavailable variable".into());
                    }
                    same(&local.ty, expected)?;
                    return Ok(if local.borrowed {
                        format!("&mut *v_{n}")
                    } else {
                        format!("&mut v_{n}")
                    });
                }
                Expr::Field(..) => {
                    let (n, parts) = local_path(inner).ok_or("&mut field requires a named record path")?;
                    let local = self.locals.get(n).ok_or_else(|| format!("unknown variable {n}"))?;
                    if !local.live || (local.borrowed && !local.mutable) {
                        return Err("exclusive borrow of unavailable record field".into());
                    }
                    let prefix = if local.borrowed {
                        format!("(*v_{n})")
                    } else {
                        format!("v_{n}")
                    };
                    let projected = self.eval(inner, true)?;
                    same(&projected.ty, expected)?;
                    return Ok(format!(
                        "&mut {prefix}{}",
                        parts.iter().map(|p| format!(".f_{p}")).collect::<String>()
                    ));
                }
                _ => return Err("&mut requires a live variable or direct record field".into()),
            }
        }
        let value = self.eval(inner, true)?;
        same(&value.ty, expected)?;
        Ok(if value.borrowed {
            value.code
        } else {
            format!("&{}", value.code)
        })
    }
    fn borrow_builtin(&mut self, expr: &Expr, mode: u8, expected: &Ty) -> Result<String, String> {
        if matches!(expr, Expr::Borrow(..)) {
            self.borrow_arg(expr, mode, expected)
        } else {
            let v = self.eval(expr, true)?;
            same(&v.ty, expected)?;
            Ok(if v.borrowed { v.code } else { format!("&{}", v.code) })
        }
    }
    fn call(&mut self, name: &str, generic: &[Ty], actual: &[Expr], line: usize) -> Result<Value, String> {
        if let Some((base, member)) = name.rsplit_once('.') {
            let full = qualified(self.module, base);
            if variant(self.modules, &full).is_some() {
                if !generic.is_empty() {
                    return Err("variant constructors take no type parameters".into());
                }
                if actual.len() > 1 {
                    return Err("case accepts at most one payload".into());
                }
                return self.variant_case(&full, member, actual.first());
            }
        }
        let targs = generic.iter().map(|x| self.type_of(x)).collect::<Result<Vec<_>, _>>()?;
        let spec = match name {
            "bytes" | "read" => {
                if actual.len() != 1 || !targs.is_empty() {
                    return Err(format!("{name} expects capacity"));
                }
                (vec![Ty::Int], Ty::Bytes, "bytes")
            }
            "arg" => {
                if actual.len() != 2 || !targs.is_empty() {
                    return Err("arg(index,cap) expected".into());
                }
                (vec![Ty::Int, Ty::Int], Ty::Bytes, "arg")
            }
            "arg_count" => {
                if !actual.is_empty() || !targs.is_empty() {
                    return Err("arg_count() takes no arguments".into());
                }
                return Ok(Value {
                    ty: Ty::Int,
                    code: "host::arg_count()?".into(),
                    borrowed: false,
                });
            }
            "length" => {
                if actual.len() != 1 || !targs.is_empty() {
                    return Err("length(collection) expected".into());
                }
                let inner = match &actual[0] {
                    Expr::Borrow(true, _) => return Err("length requires immutable borrow".into()),
                    Expr::Borrow(false, e) => e.as_ref(),
                    e => e,
                };
                let v = self.eval(inner, true)?;
                if !matches!(v.ty, Ty::Bytes | Ty::Seq(_)) {
                    return Err("length expects Bytes or Seq".into());
                }
                return Ok(Value {
                    ty: Ty::Int,
                    code: format!(
                        "host::length({})?",
                        if v.borrowed { v.code } else { format!("&{}", v.code) }
                    ),
                    borrowed: false,
                });
            }
            "get" => {
                if actual.len() != 2 || !targs.is_empty() {
                    return Err("get(bytes,index) expected".into());
                }
                let a = self.borrow_builtin(&actual[0], 1, &Ty::Bytes)?;
                let index = self.eval(&actual[1], false)?;
                same(&index.ty, &Ty::Int)?;
                if let Some(trace) = &mut self.trace {
                    trace.collection(line, name, &Ty::Bytes);
                }
                return Ok(Value {
                    ty: Ty::Int,
                    code: format!("host::get({a}, {})?", index.code),
                    borrowed: false,
                });
            }
            "at" => {
                if actual.len() != 2 || !targs.is_empty() {
                    return Err("at(seq,index) expected".into());
                }
                let inner = match &actual[0] {
                    Expr::Borrow(true, _) => return Err("at requires immutable borrow".into()),
                    Expr::Borrow(false, e) => e.as_ref(),
                    e => e,
                };
                let v = self.eval(inner, true)?;
                let Ty::Seq(element) = v.ty else {
                    return Err("at expects Seq".into());
                };
                let index = self.eval(&actual[1], false)?;
                same(&index.ty, &Ty::Int)?;
                if let Some(trace) = &mut self.trace {
                    trace.collection(line, name, &Ty::Seq(element.clone()));
                }
                let code = format!(
                    "host::at({}, {})?",
                    if v.borrowed { v.code } else { format!("&{}", v.code) },
                    index.code
                );
                if scalar(&element) {
                    return Ok(Value {
                        ty: *element,
                        code: format!("*{code}"),
                        borrowed: false,
                    });
                }
                return Ok(Value {
                    ty: *element,
                    code,
                    borrowed: true,
                });
            }
            "seq" => {
                if targs.len() != 1 || actual.len() != 1 {
                    return Err("seq[T](cap) expected".into());
                }
                (vec![Ty::Int], Ty::Seq(Box::new(targs[0].clone())), "seq")
            }
            "push" => {
                if actual.len() != 2 || !targs.is_empty() {
                    return Err("push(bytes,byte) expected".into());
                }
                (vec![Ty::Bytes, Ty::Int], Ty::Bytes, "push")
            }
            "append" | "replace" => {
                if targs.len() != 1 || actual.len() != if name == "append" { 2 } else { 3 } {
                    return Err(format!("{name}[T](seq,... ) expected"));
                }
                let seq = Ty::Seq(Box::new(targs[0].clone()));
                let mut params = vec![seq.clone()];
                if name == "replace" {
                    params.push(Ty::Int);
                }
                params.push(targs[0].clone());
                (params, seq, name)
            }
            "append_to" | "set_at" | "push_to" => {
                let arity = if name == "set_at" { 3 } else { 2 };
                let (ty, element) = if name == "push_to" {
                    if !targs.is_empty() || actual.len() != 2 {
                        return Err("push_to(&mut bytes,byte) expected".into());
                    }
                    (Ty::Bytes, &Ty::Int)
                } else {
                    if targs.len() != 1 || actual.len() != arity {
                        return Err(format!("{name}[T](&mut seq,... ) expected"));
                    }
                    (Ty::Seq(Box::new(targs[0].clone())), &targs[0])
                };
                let target = self.borrow_arg(&actual[0], 2, &ty)?;
                let start = self.trace.as_ref().map_or(0, |t| t.events.len());
                let index = if name == "set_at" {
                    let idx = self.eval(&actual[1], false)?;
                    same(&idx.ty, &Ty::Int)?;
                    Some(idx.code)
                } else {
                    None
                };
                let item_start = self.trace.as_ref().map_or(0, |t| t.events.len());
                let item = self.eval(&actual[arity - 1], false)?;
                same(&item.ty, element)?;
                if item.borrowed {
                    return Err("cannot append borrowed value".into());
                }
                let code = match &mut self.trace {
                    Some(trace) => trace.mutation(
                        line,
                        name,
                        &actual[0],
                        element,
                        (&target, index.as_deref(), &item.code),
                        start..item_start,
                    ),
                    None => match index {
                        Some(i) => format!("host::set_at({target}, {i}, {})?", item.code),
                        None if name == "push_to" => format!("host::push_to({target},{})?", item.code),
                        None => format!("host::append_to({target}, {})?", item.code),
                    },
                };
                return Ok(Value {
                    ty: Ty::Int,
                    code,
                    borrowed: false,
                });
            }
            "pop" | "truncate" => {
                let arity = if name == "pop" { 1 } else { 2 };
                if targs.len() != 1 || actual.len() != arity {
                    return Err(format!("{name}[T](&mut seq[,length]) expected"));
                }
                let target = self.borrow_arg(&actual[0], 2, &Ty::Seq(Box::new(targs[0].clone())))?;
                if name == "pop" {
                    if let Some(trace) = &mut self.trace {
                        trace.write(name, &actual[0]);
                    }
                    return Ok(Value {
                        ty: targs[0].clone(),
                        code: format!("host::pop({target})?"),
                        borrowed: false,
                    });
                }
                let n = self.eval(&actual[1], false)?;
                same(&n.ty, &Ty::Int)?;
                if let Some(trace) = &mut self.trace {
                    trace.write(name, &actual[0]);
                }
                return Ok(Value {
                    ty: Ty::Int,
                    code: format!("host::truncate({target},{})?", n.code),
                    borrowed: false,
                });
            }
            "append_bytes_to" => {
                if !targs.is_empty() || actual.len() != 4 {
                    return Err("append_bytes_to(&mut bytes,input,start,length) expected".into());
                }
                let target = self.borrow_arg(&actual[0], 2, &Ty::Bytes)?;
                let input = self.borrow_builtin(&actual[1], 1, &Ty::Bytes)?;
                let start = self.eval(&actual[2], false)?;
                same(&start.ty, &Ty::Int)?;
                let count = self.eval(&actual[3], false)?;
                same(&count.ty, &Ty::Int)?;
                if let Some(trace) = &mut self.trace {
                    trace.write(name, &actual[0]);
                }
                return Ok(Value {
                    ty: Ty::Int,
                    code: format!(
                        "host::append_bytes_to({target}, {input}, {}, {})?",
                        start.code, count.code
                    ),
                    borrowed: false,
                });
            }
            "slice" => {
                if actual.len() != 4 || !targs.is_empty() {
                    return Err("slice(bytes,start,length,capacity) expected".into());
                }
                let a = self.borrow_builtin(&actual[0], 1, &Ty::Bytes)?;
                let mut codes = vec![a];
                for e in &actual[1..] {
                    let v = self.eval(e, false)?;
                    same(&v.ty, &Ty::Int)?;
                    codes.push(v.code);
                }
                return Ok(Value {
                    ty: Ty::Bytes,
                    code: format!("host::slice({})?", codes.join(", ")),
                    borrowed: false,
                });
            }
            "equal" | "compare" => {
                if actual.len() != 2 || !targs.is_empty() {
                    return Err(format!("{name}(bytes,bytes) expected"));
                }
                let a = self.borrow_builtin(&actual[0], 1, &Ty::Bytes)?;
                let b = self.borrow_builtin(&actual[1], 1, &Ty::Bytes)?;
                return Ok(Value {
                    ty: if name == "equal" { Ty::Bool } else { Ty::Int },
                    code: format!("host::{name}({a}, {b})"),
                    borrowed: false,
                });
            }
            "sha256" => {
                if !targs.is_empty() || actual.len() != 1 {
                    return Err("sha256(bytes) expected".into());
                }
                let a = self.borrow_builtin(&actual[0], 1, &Ty::Bytes)?;
                return Ok(Value {
                    ty: Ty::Bytes,
                    code: format!("host::sha256({a})?"),
                    borrowed: false,
                });
            }
            "write" | "host_stderr" | "host_read" | "host_read_output" | "host_write_new" | "host_mkdir_new"
            | "host_mkdir_parents" => {
                let types = match name {
                    "host_read" | "host_read_output" => vec![Ty::Bytes, Ty::Int],
                    "host_write_new" => vec![Ty::Bytes, Ty::Bytes],
                    _ => vec![Ty::Bytes],
                };
                if actual.len() != types.len() || !targs.is_empty() {
                    return Err(format!("{name} arity mismatch"));
                }
                let mut codes = Vec::new();
                for (e, t) in actual.iter().zip(&types) {
                    if *t == Ty::Bytes {
                        codes.push(self.borrow_builtin(e, 1, t)?);
                    } else {
                        let v = self.eval(e, false)?;
                        same(&v.ty, t)?;
                        codes.push(v.code);
                    }
                }
                let ret = if matches!(name, "host_read" | "host_read_output") {
                    Ty::Bytes
                } else {
                    Ty::Int
                };
                let f = match name {
                    "write" => "stdout",
                    "host_stderr" => "stderr",
                    "host_read" => "file_read",
                    "host_read_output" => "output_read",
                    "host_write_new" => "file_create",
                    "host_mkdir_parents" => "dir_parents",
                    _ => "dir_create",
                };
                return Ok(Value {
                    ty: ret,
                    code: format!("host::{f}({})?", codes.join(", ")),
                    borrowed: false,
                });
            }
            "host_run_dir" => {
                if actual.len() != 1 || !targs.is_empty() {
                    return Err("host_run_dir(prefix) expected".into());
                }
                let prefix = self.borrow_builtin(&actual[0], 1, &Ty::Bytes)?;
                return Ok(Value {
                    ty: Ty::Bytes,
                    code: format!("host::run_dir({prefix})?"),
                    borrowed: false,
                });
            }
            "host_self_sha256" => {
                if !actual.is_empty() || !targs.is_empty() {
                    return Err("host_self_sha256() expected".into());
                }
                return Ok(Value {
                    ty: Ty::Bytes,
                    code: "host::self_sha256()?".into(),
                    borrowed: false,
                });
            }
            "host_self_path" => {
                if !actual.is_empty() || !targs.is_empty() {
                    return Err("host_self_path() expected".into());
                }
                return Ok(Value {
                    ty: Ty::Bytes,
                    code: "host::self_path()?".into(),
                    borrowed: false,
                });
            }
            "host_stamp" => {
                if !actual.is_empty() || !targs.is_empty() {
                    return Err("host_stamp() expected".into());
                }
                return Ok(Value {
                    ty: Ty::Bytes,
                    code: "host::stamp()?".into(),
                    borrowed: false,
                });
            }
            "host_source_root" | "host_output_root" => {
                if !actual.is_empty() || !targs.is_empty() {
                    return Err(format!("{name}() expected"));
                }
                let f = if name == "host_source_root" {
                    "source_root"
                } else {
                    "output_root"
                };
                return Ok(Value {
                    ty: Ty::Bytes,
                    code: format!("host::{f}()?"),
                    borrowed: false,
                });
            }
            "host_source_path" => {
                if actual.len() != 1 || !targs.is_empty() {
                    return Err("host_source_path(relative) expected".into());
                }
                let relative = self.borrow_builtin(&actual[0], 1, &Ty::Bytes)?;
                return Ok(Value {
                    ty: Ty::Bytes,
                    code: format!("host::source_path({relative})?"),
                    borrowed: false,
                });
            }
            "host_install_executable" => {
                if actual.len() != 2 || !targs.is_empty() {
                    return Err("host_install_executable(source,destination) expected".into());
                }
                let src = self.borrow_builtin(&actual[0], 1, &Ty::Bytes)?;
                let dest = self.borrow_builtin(&actual[1], 1, &Ty::Bytes)?;
                return Ok(Value {
                    ty: Ty::Int,
                    code: format!("host::install_executable({src},{dest})?"),
                    borrowed: false,
                });
            }
            "host_run" => {
                if actual.len() != 4 || !targs.is_empty() {
                    return Err("host_run(tool,args,timeout_ms,cap) expected".into());
                }
                let tool = self.borrow_builtin(&actual[0], 1, &Ty::Bytes)?;
                let args = self.borrow_builtin(&actual[1], 1, &Ty::Seq(Box::new(Ty::Bytes)))?;
                let timeout = self.eval(&actual[2], false)?;
                same(&timeout.ty, &Ty::Int)?;
                let cap = self.eval(&actual[3], false)?;
                same(&cap.ty, &Ty::Int)?;
                return Ok(Value {
                    ty: Ty::Process,
                    code: format!("host::process({tool},{args},{},{})?", timeout.code, cap.code),
                    borrowed: false,
                });
            }
            "fail" => {
                if targs.len() != 1 || actual.len() != 1 {
                    return Err("fail[T](bytes) requires explicit result type".into());
                }
                let a = self.borrow_builtin(&actual[0], 1, &Ty::Bytes)?;
                return Ok(Value {
                    ty: targs[0].clone(),
                    code: format!("host::fail::<{}>({a})?", rust_type(&targs[0])),
                    borrowed: false,
                });
            }
            "some" | "none" | "ok" | "err" => {
                let t = match name {
                    "some" | "none" => {
                        if targs.len() != 1 {
                            return Err("Option constructor requires [T]".into());
                        }
                        Ty::Option(Box::new(targs[0].clone()))
                    }
                    _ => {
                        if targs.len() != 2 {
                            return Err("Result constructor requires [T,E]".into());
                        }
                        Ty::Result(Box::new(targs[0].clone()), Box::new(targs[1].clone()))
                    }
                };
                if name == "none" {
                    if !actual.is_empty() {
                        return Err("none takes no payload".into());
                    }
                    return Ok(Value {
                        ty: t,
                        code: "None".into(),
                        borrowed: false,
                    });
                }
                if actual.len() != 1 {
                    return Err("constructor takes one payload".into());
                }
                let expected = match (&t, name) {
                    (Ty::Option(x), _) => x.as_ref(),
                    (Ty::Result(x, _), "ok") => x.as_ref(),
                    (Ty::Result(_, y), _) => y.as_ref(),
                    _ => unreachable!(),
                };
                let v = self.eval(&actual[0], false)?;
                same(&v.ty, expected)?;
                if v.borrowed {
                    return Err("borrowed value cannot be stored".into());
                }
                let ctor = match name {
                    "some" => "Some",
                    "ok" => "Ok",
                    _ => "Err",
                };
                return Ok(Value {
                    ty: t,
                    code: format!("{ctor}({})", v.code),
                    borrowed: false,
                });
            }
            _ => {
                if !targs.is_empty() {
                    return Err("type arguments only on intrinsic calls".into());
                }
                let full = qualified(self.module, name);
                let (owner, n) = full.split_once('.').ok_or("invalid function")?;
                let module = module_by(self.modules, owner)?;
                let f = module
                    .functions
                    .iter()
                    .find(|f| f.name == n)
                    .ok_or_else(|| format!("unknown function {full}"))?;
                if owner != self.module.name
                    && (!f.public
                        || !self.module.imports.iter().any(|s| {
                            s.rsplit('/')
                                .next()
                                .is_some_and(|p| p.eq_ignore_ascii_case(&format!("{owner}.ral")))
                        }))
                {
                    return Err(format!("private or unimported function {full}"));
                }
                if f.args.len() != actual.len() {
                    return Err(format!("argument count mismatch in {full}"));
                }
                let params = f
                    .args
                    .iter()
                    .map(|(_, t, mode)| Ok((ty(module, self.modules, t)?, *mode)))
                    .collect::<Result<Vec<_>, String>>()?;
                let ret = ty(module, self.modules, &f.ret)?;
                self.calls.insert(full.clone());
                let mut loans = HashMap::<&str, u8>::new();
                for (e, (_, parameter_mode)) in actual.iter().zip(&params) {
                    let loan = match e {
                        Expr::Borrow(m, inner) => {
                            if let Expr::Name(n) = inner.as_ref() {
                                Some((n.as_str(), if *m { 2 } else { 1 }))
                            } else {
                                None
                            }
                        }
                        Expr::Name(n) if *parameter_mode != 0 => Some((n.as_str(), *parameter_mode)),
                        _ => None,
                    };
                    if let Some((n, mode)) = loan {
                        if loans.insert(n, mode).is_some_and(|prior| prior == 2 || mode == 2) {
                            return Err("exclusive borrow aliases another argument".into());
                        }
                    }
                }
                let mut codes = Vec::new();
                let mut boundaries = Vec::new();
                for (e, (t, mode)) in actual.iter().zip(&params) {
                    if let Some(trace) = &self.trace {
                        boundaries.push(trace.events.len());
                    }
                    if *mode != 0 {
                        codes.push(self.borrow_arg(e, *mode, t)?);
                    } else {
                        let v = self.eval(e, false)?;
                        same(&v.ty, t)?;
                        if v.borrowed {
                            return Err("borrowed value cannot be passed by value".into());
                        }
                        codes.push(v.code);
                    }
                }
                if let Some(trace) = &mut self.trace {
                    boundaries.push(trace.events.len());
                    trace.call(line, &full, actual, &params, &ret, &self.locals, &boundaries);
                }
                return Ok(Value {
                    ty: ret,
                    code: format!("crate::m_{}::fn_{}({})?", id(owner), id(n), codes.join(", ")),
                    borrowed: false,
                });
            }
        };
        let (types, ret, f) = spec;
        let mut codes = Vec::new();
        for (e, t) in actual.iter().zip(&types) {
            let v = self.eval(e, false)?;
            same(&v.ty, t)?;
            if v.borrowed {
                return Err("borrowed argument cannot move".into());
            }
            codes.push(v.code);
        }
        if let Some(trace) = &mut self.trace {
            if matches!(name, "seq" | "bytes" | "push" | "append" | "replace") {
                trace.collection(line, name, &ret);
            }
        }
        let f = if name == "read" { "stdin" } else { f };
        let call = if name == "seq" {
            format!("host::seq::<{}>({})?", rust_type(&targs[0]), codes.join(", "))
        } else {
            format!("host::{f}({})?", codes.join(", "))
        };
        Ok(Value {
            ty: ret,
            code: call,
            borrowed: false,
        })
    }
    fn end_path(&mut self) {
        // Neutral element for continuation ownership joins. Never read again
        // on this path; the enclosing block is marked terminated.
        for local in self.locals.values_mut() {
            local.live = true;
            local.moved_fields.clear();
        }
    }
    fn check_loop_exit(&self, entry: Option<&HashMap<String, Local>>) -> Result<(), String> {
        for (name, before) in entry.ok_or("jump outside bounded loop")? {
            let after = self.locals.get(name).ok_or("missing loop local")?;
            if before.live && (!after.live || !after.moved_fields.is_subset(&before.moved_fields)) {
                return Err(format!("bounded loop can consume {name} at a loop exit"));
            }
        }
        Ok(())
    }
    fn block(
        &mut self,
        stmts: &[Stmt],
        ret: &Ty,
        loop_entry: Option<&HashMap<String, Local>>,
    ) -> Result<(String, bool), String> {
        let before = self.locals.keys().cloned().collect::<HashSet<_>>();
        let mut code = String::new();
        let mut terminated = false;
        for stmt in stmts {
            if terminated {
                return Err("unreachable statement after return or break".into());
            }
            match stmt {
                Stmt::Let(n, t, e) => {
                    if self.locals.contains_key(n) {
                        return Err(format!("duplicate local {n}"));
                    }
                    let t = self.type_of(t)?;
                    let v = self.eval(e, false)?;
                    same(&v.ty, &t)?;
                    if v.borrowed {
                        return Err("cannot store borrowed value".into());
                    }
                    let rust = rust_type(&t);
                    self.locals.insert(
                        n.clone(),
                        Local {
                            ty: t,
                            live: true,
                            borrowed: false,
                            mutable: false,
                            moved_fields: HashSet::new(),
                        },
                    );
                    code.push_str(&format!("let mut v_{n}: {rust} = {};\n", v.code));
                }
                Stmt::Assign(n, e) => {
                    let local = self
                        .locals
                        .get(n)
                        .ok_or_else(|| format!("unknown variable {n}"))?
                        .clone();
                    if local.borrowed {
                        return Err("cannot assign to borrowed binding".into());
                    }
                    let v = self.eval(e, false)?;
                    same(&v.ty, &local.ty)?;
                    if v.borrowed {
                        return Err("cannot assign borrowed value".into());
                    }
                    let local = self.locals.get_mut(n).unwrap();
                    local.live = true;
                    local.moved_fields.clear();
                    code.push_str(&format!("v_{n} = {};\n", v.code));
                }
                Stmt::AssignField(target, e) => {
                    let (n, parts) = local_path(target).ok_or("field assignment requires a named record field")?;
                    if !matches!(target, Expr::Field(..)) || parts.is_empty() {
                        return Err("field assignment requires a named record field".into());
                    }
                    let local = self.locals.get(n).ok_or_else(|| format!("unknown variable {n}"))?;
                    let path = parts.join(".");
                    if !local.live || local.moved_fields.iter().any(|moved| paths_overlap(moved, &path)) {
                        return Err(format!("use after move: {n}.{path}"));
                    }
                    if local.borrowed && !local.mutable {
                        return Err("cannot assign through shared borrow".into());
                    }
                    let mut field_ty = local.ty.clone();
                    for part in &parts {
                        let Ty::Named(full) = &field_ty else {
                            return Err("field assignment requires record".into());
                        };
                        let (owner, decl) = record(self.modules, full).ok_or("field assignment requires record")?;
                        let (_, t) = decl
                            .iter()
                            .find(|(name, _)| name == part)
                            .ok_or_else(|| format!("unknown field {part}"))?;
                        field_ty = ty(owner, self.modules, t)?;
                    }
                    if !scalar(&field_ty) {
                        return Err("field assignment requires Int or Bool".into());
                    }
                    let v = self.eval(e, false)?;
                    same(&v.ty, &field_ty)?;
                    let local = self.locals.get(n).unwrap();
                    if !local.live || local.moved_fields.iter().any(|moved| paths_overlap(moved, &path)) {
                        return Err(format!("use after move: {n}.{path}"));
                    }
                    if let Some(trace) = &mut self.trace {
                        trace.write("assign", target);
                    }
                    code.push_str(&format!(
                        "v_{n}{} = {};\n",
                        parts.iter().map(|part| format!(".f_{part}")).collect::<String>(),
                        v.code
                    ));
                }
                Stmt::Expr(e) => {
                    let v = self.eval(e, false)?;
                    if v.borrowed {
                        return Err("borrowed expression must be projected or matched".into());
                    }
                    code.push_str(&format!("let _ = {};\n", v.code));
                }
                Stmt::Return(e) => {
                    let v = self.eval(e, false)?;
                    same(&v.ty, ret)?;
                    if v.borrowed {
                        return Err("cannot return borrowed value".into());
                    }
                    code.push_str(&format!("return Ok({});\n", v.code));
                    terminated = true;
                    self.end_path();
                }
                Stmt::Break => {
                    self.check_loop_exit(loop_entry)?;
                    let flag = self.loops.last().ok_or("break outside bounded loop")?;
                    if let Some(flag) = flag {
                        code.push_str(&format!("{flag}=true;"));
                    }
                    code.push_str("break;\n");
                    terminated = true;
                    self.end_path();
                }
                Stmt::Continue => {
                    self.check_loop_exit(loop_entry)?;
                    code.push_str("continue;\n");
                    terminated = true;
                    self.end_path();
                }
                Stmt::If(cond, yes, no) => {
                    let c = self.eval(cond, false)?;
                    same(&c.ty, &Ty::Bool)?;
                    let snapshot = self.locals.clone();
                    let (a, ar) = self.block(yes, ret, loop_entry)?;
                    let left = self.locals.clone();
                    self.locals = snapshot;
                    let (b, br) = self.block(no, ret, loop_entry)?;
                    let right = self.locals.clone();
                    for (name, local) in &mut self.locals {
                        let l = left.get(name).unwrap();
                        let r = right.get(name).unwrap();
                        local.live = l.live && r.live;
                        local.moved_fields = l.moved_fields.union(&r.moved_fields).cloned().collect();
                    }
                    code.push_str(&format!("if {} {{ {a} }} else {{ {b} }}\n", c.code));
                    terminated = ar && br;
                }
                Stmt::For(n, lim, body) => {
                    let v = self.eval(lim, false)?;
                    same(&v.ty, &Ty::Int)?;
                    let old = self.locals.clone();
                    if self.locals.contains_key(n) {
                        return Err(format!("duplicate loop binding {n}"));
                    }
                    self.locals.insert(
                        n.clone(),
                        Local {
                            ty: Ty::Int,
                            live: true,
                            borrowed: false,
                            mutable: false,
                            moved_fields: HashSet::new(),
                        },
                    );
                    self.loops.push(None);
                    let (b, _) = self.block(body, ret, Some(&old))?;
                    self.loops.pop();
                    for (name, local) in &old {
                        let after = self.locals.get(name).unwrap();
                        if local.live && (!after.live || !after.moved_fields.is_subset(&local.moved_fields)) {
                            return Err(format!("bounded loop can consume {name} on a later iteration"));
                        }
                    }
                    self.locals = old;
                    code.push_str(&format!(
                        "for v_{n} in host::count({})? {{ host::tick()?; let v_{n} = v_{n} as i64; {b} }}\n",
                        v.code
                    ));
                }
                Stmt::Loop(lim, body) => {
                    let v = self.eval(lim, false)?;
                    same(&v.ty, &Ty::Int)?;
                    let old = self.locals.clone();
                    let flag = format!("_ral_done_{}", self.next_loop);
                    self.next_loop += 1;
                    self.loops.push(Some(flag.clone()));
                    let (b, _) = self.block(body, ret, Some(&old))?;
                    self.loops.pop();
                    for (name, local) in &old {
                        let after = self.locals.get(name).unwrap();
                        if local.live && (!after.live || !after.moved_fields.is_subset(&local.moved_fields)) {
                            return Err(format!("bounded loop can consume {name} on a later iteration"));
                        }
                    }
                    self.locals = old;
                    code.push_str(&format!("let mut {flag}=false; for _ral_step in host::count({})? {{ host::tick()?; {b} }} if !{flag} {{ return Err(\"resource: loop iteration limit exhausted\".into()); }}\n",v.code));
                }
                Stmt::Match(value, arms) => {
                    let scrut = match value {
                        Expr::Name(n) if self.locals.get(n).is_some_and(|l| l.borrowed) => self.eval(value, true)?,
                        Expr::Field(..) | Expr::Case(..) => self.eval(value, true)?,
                        _ => self.eval(value, false)?,
                    };
                    let cases: Vec<(String, Option<Ty>)> = match &scrut.ty {
                        Ty::Named(n) => {
                            let (owner, v) = variant(self.modules, n).ok_or("match requires variant/Option/Result")?;
                            v.iter()
                                .map(|(c, t)| {
                                    Ok((c.clone(), t.as_ref().map(|t| ty(owner, self.modules, t)).transpose()?))
                                })
                                .collect::<Result<_, String>>()?
                        }
                        Ty::Option(t) => vec![("Some".into(), Some(*t.clone())), ("None".into(), None)],
                        Ty::Result(a, b) => vec![("Ok".into(), Some(*a.clone())), ("Err".into(), Some(*b.clone()))],
                        _ => return Err("match requires variant/Option/Result".into()),
                    };
                    if arms.len() != cases.len() {
                        return Err("non-exhaustive or duplicate match arms".into());
                    }
                    let mut seen = HashSet::new();
                    let baseline = self.locals.clone();
                    let mut branches = Vec::new();
                    let mut all_return = true;
                    let mut rust_arms = Vec::new();
                    for (case, binder, body) in arms {
                        let (prefix, name) = case.rsplit_once('.').ok_or("match arm requires Variant.Case")?;
                        let valid = match &scrut.ty {
                            Ty::Named(n) => qualified(self.module, prefix) == *n,
                            Ty::Option(_) => prefix == "Option",
                            Ty::Result(_, _) => prefix == "Result",
                            _ => false,
                        };
                        if !valid {
                            return Err(format!("wrong match variant {case}"));
                        }
                        let (_, payload) = cases
                            .iter()
                            .find(|(c, _)| c == name)
                            .ok_or_else(|| format!("unknown case {case}"))?;
                        if !seen.insert(name) {
                            return Err("duplicate match arm".into());
                        }
                        if payload.is_some() != binder.is_some() {
                            return Err("match binder arity mismatch".into());
                        }
                        self.locals = baseline.clone();
                        if let (Some(n), Some(t)) = (binder, payload) {
                            if self.locals.contains_key(n) {
                                return Err("match binder shadows local".into());
                            }
                            self.locals.insert(
                                n.clone(),
                                Local {
                                    ty: t.clone(),
                                    live: true,
                                    borrowed: scrut.borrowed,
                                    mutable: false,
                                    moved_fields: HashSet::new(),
                                },
                            );
                        }
                        let (text, returns) = self.block(body, ret, loop_entry)?;
                        all_return &= returns;
                        branches.push(self.locals.clone());
                        let pat = if let Ty::Named(t) = &scrut.ty {
                            format!("{}::c_{name}", rust_type(&Ty::Named(t.clone())))
                        } else {
                            name.into()
                        };
                        rust_arms.push(format!(
                            "{pat}{} => {{ {text} }}",
                            binder
                                .as_ref()
                                .map(|n| format!("({}v_{n})", if scrut.borrowed { "" } else { "mut " }))
                                .unwrap_or_default()
                        ));
                    }
                    self.locals = baseline;
                    for (n, local) in &mut self.locals {
                        local.live = branches.iter().all(|m| m.get(n).is_some_and(|x| x.live));
                        local.moved_fields = branches
                            .iter()
                            .flat_map(|m| m.get(n).into_iter().flat_map(|v| v.moved_fields.iter().cloned()))
                            .collect();
                    }
                    code.push_str(&format!("match {} {{ {} }}\n", scrut.code, rust_arms.join(",")));
                    terminated = all_return;
                }
            }
        }
        self.locals.retain(|n, _| before.contains(n));
        Ok((code, terminated))
    }
}
fn primitive_name(n: &str) -> bool {
    matches!(n, "Int" | "Bool" | "Bytes" | "Process" | "Seq" | "Option" | "Result")
}
// Only the opt-in binary contains this path. The field projection typechecks
// the measured T against the generated record, including nested containers.
const SEQ_REPORT: &str = r#"
fn seq_row<R,T>(_: fn(&R) -> &host::Buffer<T>, field: &str, element: &str) {
    let size = std::mem::size_of::<T>();
    let limit = host::SEQ_BUDGET / size.max(1);
    let next = if size <= 1 { "resource: capacity exceeds maximum" }
               else { "resource: sequence exceeds byte capacity" };
    assert_eq!(host::seq::<T>(-1).err().as_deref(), Some("resource: negative capacity"));
    assert!(host::seq::<T>(0).is_ok());
    assert!(host::seq::<T>(limit as i64).is_ok());
    assert_eq!(host::seq::<T>((limit + 1) as i64).err().as_deref(), Some(next));
    println!("{field}\t{element}\t{size}\t{}\t{limit}", std::mem::align_of::<T>());
}
fn seq_report() {
    println!("ral.seq-layout.v1\t{}\t{}\t{}\t{}", std::env::consts::ARCH, std::env::consts::OS,
        usize::BITS, host::SEQ_BUDGET);
"#;

pub fn generate(
    modules: &[Module],
    root: &str,
    seq_layout: bool,
    mut witnesses: Option<&mut Vec<serde_json::Value>>,
) -> Result<String, String> {
    let mut names = HashSet::new();
    let mut functions = HashMap::<String, Vec<String>>::new();
    let mut out = String::new();
    for m in modules {
        if !names.insert(&m.name) {
            return Err(format!("duplicate module {}", m.name));
        }
        let mut decls = HashSet::new();
        for (n, fields) in &m.records {
            if primitive_name(n) || !decls.insert(n) {
                return Err(format!("reserved or duplicate declaration {n}"));
            }
            if fields.is_empty() {
                return Err("empty record rejected".into());
            }
            for (_, t) in fields {
                ty(m, modules, t)?;
            }
        }
        for (n, cases) in &m.variants {
            if primitive_name(n) || !decls.insert(n) {
                return Err(format!("reserved or duplicate declaration {n}"));
            }
            let mut seen = HashSet::new();
            if cases.is_empty() {
                return Err("empty variant rejected".into());
            }
            for (c, t) in cases {
                if !seen.insert(c) {
                    return Err(format!("duplicate case {c}"));
                }
                if let Some(t) = t {
                    ty(m, modules, t)?;
                }
            }
        }
        for f in &m.functions {
            if !decls.insert(&f.name) {
                return Err(format!("duplicate declaration {}", f.name));
            }
            let mut locals = HashSet::new();
            for (n, t, mode) in &f.args {
                if !locals.insert(n) {
                    return Err(format!("duplicate parameter {n}"));
                }
                let resolved = ty(m, modules, t)?;
                if *mode > 2
                    || (*mode > 0
                        && !matches!(
                            resolved,
                            Ty::Bytes | Ty::Seq(_) | Ty::Named(_) | Ty::Option(_) | Ty::Result(_, _)
                        ))
                    || (*mode == 2 && matches!(resolved, Ty::Option(_) | Ty::Result(_, _)))
                {
                    return Err(
                        "borrowed parameters restricted to owned containers/nominals; Option/Result only immutable"
                            .into(),
                    );
                }
            }
            ty(m, modules, &f.ret)?;
        }
    }
    // Structural acyclicity prevents infinitely sized Rust types; Seq breaks the cycle by ownership indirection.
    let mut types = HashMap::<String, Vec<String>>::new();
    for m in modules {
        for (n, fields) in &m.records {
            types.insert(
                format!("{}.{}", m.name, n),
                fields
                    .iter()
                    .filter_map(|(_, t)| inline_types(m, t, modules).ok())
                    .flatten()
                    .collect(),
            );
        }
        for (n, cases) in &m.variants {
            types.insert(
                format!("{}.{}", m.name, n),
                cases
                    .iter()
                    .filter_map(|(_, t)| t.as_ref())
                    .filter_map(|t| inline_types(m, t, modules).ok())
                    .flatten()
                    .collect(),
            );
        }
    }
    for n in types.keys() {
        acyclic(n, &types, &mut HashSet::new(), &mut HashSet::new())?;
    }
    let mut report = String::new();
    for m in modules {
        out.push_str(&format!("mod m_{} {{ use crate::host;\n", id(&m.name)));
        for (name, fields) in &m.records {
            out.push_str(&format!("pub struct t_{name} {{"));
            for (field, t) in fields {
                let resolved = ty(m, modules, t)?;
                if seq_layout {
                    if let Ty::Seq(element) = &resolved {
                        let name_ty = rust_type(element);
                        let label = match element.as_ref() {
                            Ty::Named(full) => full,
                            _ => &name_ty,
                        };
                        writeln!(report,
                            "    seq_row::<m_{}::t_{name}, {name_ty}>(|r| &r.f_{field}, \"{}.{name}.{field}\", {label:?});",
                            id(&m.name), m.name).unwrap();
                    }
                }
                out.push_str(&format!("pub f_{field}: {},", rust_type(&resolved)));
            }
            out.push_str("}\n");
        }
        for (name, cases) in &m.variants {
            out.push_str(&format!("#[allow(non_camel_case_types)] pub enum t_{name} {{"));
            for (case, t) in cases {
                out.push_str(&format!("c_{case}"));
                if let Some(t) = t {
                    out.push_str(&format!("({})", rust_type(&ty(m, modules, t)?)));
                }
                out.push(',');
            }
            out.push_str("}\n");
        }
        for f in &m.functions {
            let full = format!("{}.{}", m.name, f.name);
            let mut ctx = Context {
                modules,
                module: m,
                locals: HashMap::new(),
                calls: HashSet::new(),
                trace: witnesses.as_ref().map(|_| proof_native::Trace::default()),
                loops: Vec::new(),
                next_loop: 0,
            };
            let mut args = Vec::new();
            for (n, t, mode) in &f.args {
                let ty = ctx.type_of(t)?;
                if let Some(trace) = &mut ctx.trace {
                    let mut arg = proof_native::parameter(&ty, *mode);
                    arg["name"] = serde_json::json!(n);
                    trace.parameters.push(arg);
                }
                ctx.locals.insert(
                    n.clone(),
                    Local {
                        ty: ty.clone(),
                        live: true,
                        borrowed: *mode > 0,
                        mutable: *mode == 2,
                        moved_fields: HashSet::new(),
                    },
                );
                let parameter = match (*mode, &ty) {
                    (1, Ty::Bytes) => "&[u8]".to_owned(),
                    (0, _) => rust_type(&ty),
                    (1, _) => format!("&{}", rust_type(&ty)),
                    _ => format!("&mut {}", rust_type(&ty)),
                };
                args.push(format!("{}v_{n}: {parameter}", if *mode == 0 { "mut " } else { "" }));
            }
            let return_ty = ctx.type_of(&f.ret)?;
            let (body, returns) = ctx
                .block(&f.body, &return_ty, None)
                .map_err(|error| format!("{full}: {error}"))?;
            if !returns {
                return Err(format!("function {full} can end without return"));
            }
            if let (Some(rows), Some(trace)) = (&mut witnesses, ctx.trace) {
                rows.push(trace.finish(&full, &return_ty, &body));
            }
            functions.insert(full, ctx.calls.into_iter().collect());
            out.push_str(&format!(
                "pub(super) fn fn_{}({}) -> host::R<{}> {{ host::tick()?; {} }}\n",
                f.name,
                args.join(","),
                rust_type(&return_ty),
                body
            ));
        }
        out.push_str("}\n");
    }
    for n in functions.keys() {
        acyclic(n, &functions, &mut HashSet::new(), &mut HashSet::new())?;
    }
    if let Some(rows) = witnesses {
        proof_native::contracts(rows);
    }
    let main = module_by(modules, root)?
        .functions
        .iter()
        .find(|f| f.name == "main" && f.public && f.args.is_empty() && f.ret == Ty::Int)
        .ok_or("root module requires `pub fn main() -> Int`")?;
    let _ = main;
    if seq_layout {
        out.push_str(SEQ_REPORT);
        out.push_str(&report);
        out.push_str(
            "}\nfn main() { if std::env::args_os().skip(1).eq([\"--ral-seq-layout-v1\"]) { return seq_report(); } ",
        );
    } else {
        out.push_str("fn main() { ");
    }
    out.push_str(&format!("match m_{}::fn_main() {{ Ok(code) if (0..=255).contains(&code) => std::process::exit(code as i32), Ok(_) => {{ eprintln!(\"resource: exit code out of range\"); std::process::exit(1); }}, Err(e) => {{ eprintln!(\"{{e}}\"); std::process::exit(1); }} }} }}\n",id(root)));
    Ok(out)
}
fn inline_types(m: &Module, t: &Ty, modules: &[Module]) -> Result<Vec<String>, String> {
    match ty(m, modules, t)? {
        Ty::Named(n) => Ok(vec![n]),
        Ty::Option(x) => inline_types(m, &x, modules),
        Ty::Result(a, b) => {
            let mut x = inline_types(m, &a, modules)?;
            x.extend(inline_types(m, &b, modules)?);
            Ok(x)
        }
        _ => Ok(Vec::new()),
    }
}
fn acyclic(
    n: &str,
    graph: &HashMap<String, Vec<String>>,
    done: &mut HashSet<String>,
    active: &mut HashSet<String>,
) -> Result<(), String> {
    if done.contains(n) {
        return Ok(());
    }
    if active.len() >= 128 {
        return Err(format!("type/call chain exceeds 128: {n}"));
    }
    if !active.insert(n.to_owned()) {
        return Err(format!(
            "recursive type or function {n}: explicit bounded iteration required"
        ));
    }
    if let Some(next) = graph.get(n) {
        for child in next {
            acyclic(child, graph, done, active)?;
        }
    }
    active.remove(n);
    done.insert(n.to_owned());
    Ok(())
}
