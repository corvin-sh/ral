//! Opt-in collection normal form. Instructions drive both rendering and evidence.
//! Events are static, post-order occurrences within one function, not a runtime trace.
use super::{local_path, scalar, Expr, HashMap, Local, Ty};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::fmt::Write;

#[derive(Clone, Copy)]
#[repr(u8)]
enum Step {
    Reserve = 1,
    Index = 2,
    Item = 3,
    Append = 4,
    Set = 5,
    Push = 6,
}

fn type_name(t: &Ty) -> String {
    match t {
        Ty::Named(n) => n.clone(),
        Ty::Seq(a) => format!("Seq[{}]", type_name(a)),
        Ty::Option(a) => format!("Option[{}]", type_name(a)),
        Ty::Result(a, b) => format!("Result[{},{}]", type_name(a), type_name(b)),
        Ty::Int => "Int".into(),
        Ty::Bool => "Bool".into(),
        Ty::Bytes => "Bytes".into(),
        Ty::Process => "Process".into(),
    }
}

fn place(expr: &Expr) -> Option<String> {
    let expr = match expr {
        Expr::Borrow(_, inner) => inner,
        expr => expr,
    };
    let (name, fields) = local_path(expr)?;
    let mut path = name.to_owned();
    for field in fields {
        path.push('.');
        path.push_str(field);
    }
    Some(path)
}

// A borrow through at(xs, i) is backed by xs, not a new local for its result.
// No alias assumption about unequal indices: protect the entire sequence.
fn borrowed_root(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Borrow(_, inner) => borrowed_root(inner),
        Expr::Call(name, _, args, _) if name == "at" => borrowed_root(&args[0]),
        Expr::Field(base, _) if local_path(base).is_none() => borrowed_root(base),
        _ => place(expr),
    }
}

pub(super) fn parameter(t: &Ty, mode: u8) -> Value {
    let access = match mode {
        2 => "exclusive",
        1 => "shared",
        _ if scalar(t) => "copy",
        _ => "move",
    };
    json!({"type": type_name(t), "access": access})
}

#[derive(Default)]
pub(super) struct Trace {
    pub parameters: Vec<Value>,
    pub events: Vec<Value>,
}

impl Trace {
    pub fn finish(self, name: &str, result: &Ty, body: &str) -> Value {
        let mut row = json!({"function": name, "parameters": self.parameters, "result": type_name(result),
                             "body_sha256": crate::core_driver::sha256(body.as_bytes())});
        row["events"] = Value::Array(self.events);
        row
    }

    pub fn write(&mut self, op: &str, dst: &Expr) {
        let target = place(dst).expect("checked exclusive place");
        self.events.push(json!({"kind": "write", "op": op, "target": target}));
    }

    #[allow(clippy::too_many_arguments)]
    pub fn call(
        &mut self,
        line: usize,
        callee: &str,
        actual: &[Expr],
        params: &[(Ty, u8)],
        result: &Ty,
        locals: &HashMap<String, Local>,
        boundaries: &[usize],
    ) {
        let arguments: Vec<_> = actual
            .iter()
            .zip(params)
            .zip(boundaries.windows(2))
            .map(|((expr, (t, mode)), span)| {
                let mut arg = parameter(t, *mode);
                // A payload-free variant such as Flag.On also parses as a dotted path.
                let path = if *mode == 1 { borrowed_root(expr) } else { place(expr) };
                arg["place"] = json!(path.filter(|p| locals.contains_key(p.split('.').next().unwrap())));
                arg["events"] = json!(span);
                arg
            })
            .collect();
        self.events.push(json!({"kind": "call", "line": line, "callee": callee,
                                "arguments": arguments, "result": type_name(result)}));
    }

    pub fn collection(&mut self, line: usize, op: &str, ty: &Ty) {
        self.events
            .push(json!({"kind": "collection", "line": line, "op": op, "type": type_name(ty)}));
    }

    // Both spans are half-open in this function's event array. An item can
    // itself contain calls and mutations; no child body is inlined or copied.
    pub fn mutation(
        &mut self,
        line: usize,
        op: &str,
        dst: &Expr,
        item: &Ty,
        (target, position, value): (&str, Option<&str>, &str),
        index: std::ops::Range<usize>,
    ) -> String {
        use Step::*;
        let plan: &[Step] = match op {
            "append_to" => &[Reserve, Item, Append],
            "set_at" => &[Reserve, Index, Item, Set],
            "push_to" => &[Reserve, Item, Push],
            _ => unreachable!("not a collection mutation"),
        };
        let mut code = String::new();
        for step in plan {
            match step {
                Reserve => write!(code, "{{ let __pn_dst = {target}; "),
                Index => write!(code, "let __pn_index = {}; ", position.expect("set_at has an index")),
                Item => write!(code, "let __pn_item = {value}; "),
                Append => code.write_str("host::append_to(__pn_dst, __pn_item)? }"),
                Set => code.write_str("host::set_at(__pn_dst, __pn_index, __pn_item)? }"),
                Push => code.write_str("host::push_to(__pn_dst, __pn_item)? }"),
            }
            .expect("writing to String");
        }
        let steps: Vec<_> = plan.iter().map(|s| *s as u8).collect();
        self.events.push(json!({
            "kind": "mutation", "line": line, "op": op, "steps": steps,
            "target": place(dst).expect("borrow_arg accepted a named exclusive place"),
            "item_type": type_name(item), "index_events": [index.start, index.end],
            "item_events": [index.end, self.events.len()],
            "lowered_sha256": crate::core_driver::sha256(code.as_bytes()),
        }));
        code
    }
}

// Called only after the backend has checked the whole call DAG and depth bound.
// Exclusive parameters are the only places a caller can observe after the call.
// Keep locals in events for operand frame checks, never in the exported summary.
pub(super) fn contracts(rows: &mut [Value]) {
    let ids: HashMap<_, _> = rows
        .iter()
        .enumerate()
        .map(|(i, row)| (row["function"].as_str().unwrap().to_owned(), i))
        .collect();
    for i in 0..rows.len() {
        summarize(i, rows, &ids);
    }
}

fn summarize(i: usize, rows: &mut [Value], ids: &HashMap<String, usize>) {
    if rows[i].get("contract_sha256").is_some() {
        return;
    }
    let mut writes = BTreeSet::new();
    for j in 0..rows[i]["events"].as_array().unwrap().len() {
        let event = &rows[i]["events"][j];
        if event["kind"] == "collection" {
            continue;
        }
        if event["kind"] != "call" {
            writes.insert(event["target"].as_str().unwrap().to_owned());
            continue;
        }
        let child = ids[event["callee"].as_str().unwrap()];
        summarize(child, rows, ids);
        let callee = &rows[child];
        let params = callee["parameters"].as_array().unwrap();
        let args = &rows[i]["events"][j]["arguments"];
        for path in callee["may_write"].as_array().unwrap() {
            let path = path.as_str().unwrap();
            let root = path.split('.').next().unwrap();
            let slot = params.iter().position(|p| p["name"] == root).unwrap();
            let actual = args[slot]["place"]
                .as_str()
                .expect("exclusive argument is a named place");
            writes.insert(format!("{actual}{}", &path[root.len()..]));
        }
        rows[i]["events"][j]["contract_sha256"] = callee["contract_sha256"].clone();
    }
    let row = &mut rows[i];
    let params = row["parameters"].as_array().unwrap();
    writes.retain(|path| {
        let root = path.split('.').next().unwrap();
        params.iter().any(|p| p["access"] == "exclusive" && p["name"] == root)
    });
    row["may_write"] = json!(writes);
    // The dependency digests are now part of this row, including calls with no writes.
    let bytes = serde_json::to_vec(row).expect("serializable proof-native event row");
    row["contract_sha256"] = json!(crate::core_driver::sha256(&bytes));
}
