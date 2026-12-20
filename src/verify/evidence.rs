//! Optional, occurrence-preserving export at the VC constructors. The verifier's
//! existing strings are intern keys, never parsed as compound SMT expressions.
//! A node not built by a supported constructor cannot enter a successful export.
use super::{model_entries, Program, Solver, Ty, TypeShape};
use ring::digest::{Context, SHA256};
use serde_json::{json, Value};
use std::cell::RefCell;
use std::collections::HashMap;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::Path;

fn digest(bytes: &[u8]) -> String {
    hex(ring::digest::digest(&SHA256, bytes).as_ref())
}

fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    bytes.iter().fold(String::with_capacity(bytes.len() * 2), |mut out, b| {
        write!(out, "{b:02x}").unwrap();
        out
    })
}

fn compiler_digest() -> io::Result<String> {
    let mut hash = Context::new(&SHA256);
    let mut file = File::open(std::env::current_exe()?)?;
    let mut buf = [0; 65536];
    loop {
        let n = io::Read::read(&mut file, &mut buf)?;
        if n == 0 {
            return Ok(hex(hash.finish().as_ref()));
        }
        hash.update(&buf[..n]);
    }
}

#[derive(Default)]
struct Graph {
    ids: HashMap<String, usize>,
    nodes: Vec<Value>,
}

impl Graph {
    fn add(&mut self, term: &str, node: Value) -> usize {
        // The same SMT spelling (including param_0) can be rebound at
        // another sort in a later function. Never reuse the old children.
        if let Some(&id) = self.ids.get(term) {
            if self.nodes[id] == node {
                return id;
            }
        }
        let index = self.nodes.len();
        self.ids.insert(term.into(), index);
        self.nodes.push(node);
        index
    }

    fn get(&mut self, term: &str, sort: &str) -> Option<usize> {
        if let Some(&id) = self.ids.get(term) {
            return (self.nodes[id][0] == sort).then_some(id);
        }
        if sort == "Int" && !term.is_empty() && term.bytes().all(|c| c.is_ascii_digit()) {
            return Some(self.add(term, json!(["Int", "lit", term])));
        }
        if sort == "Prop" && matches!(term, "true" | "false") {
            return Some(self.add(term, json!(["Prop", "bool", term == "true"])));
        }
        None
    }

    fn application(&mut self, term: &str, op: &str, left: &str, right: Option<&str>) {
        let (input, output) = match op {
            "+" | "-" => ("Int", "Int"),
            "=" if self.get(left, "Prop").is_some() => ("Prop", "Prop"),
            "<" | "<=" | ">" | ">=" | "=" => ("Int", "Prop"),
            "and" | "or" | "not" => ("Prop", "Prop"),
            _ => return,
        };
        let Some(a) = self.get(left, input) else { return };
        let node = if let Some(right) = right {
            let Some(b) = self.get(right, input) else { return };
            json!([output, op, a, b])
        } else {
            json!([output, op, a])
        };
        self.add(term, node);
    }

    fn conditional(&mut self, term: &str, condition: &str, yes: &str, no: &str, sort: &str) {
        let Some(test) = self.get(condition, "Prop") else {
            return;
        };
        let Some(y) = self.get(yes, sort) else { return };
        let Some(n) = self.get(no, sort) else { return };
        self.add(term, json!([sort, "ite", test, y, n]));
    }

    fn formula(&mut self, text: &str) -> Result<usize, String> {
        self.get(text, "Prop")
            .ok_or_else(|| "unsupported typed VC expression".into())
    }
}

pub(super) struct Evidence {
    source: String,
    graph: RefCell<Graph>,
    types: Vec<Value>,
    queries: Vec<Value>,
}

impl Evidence {
    pub(super) fn new(program: &Program, text: &str) -> Result<Self, String> {
        let mut types = Vec::new();
        for decl in &program.types {
            let shape = match &decl.shape {
                TypeShape::Range { min, max } => json!({"range":[min,max]}),
                TypeShape::Enum(cases) => json!({"enum":cases}),
                _ => return Err(format!("unsupported typed VC type {}", decl.name)),
            };
            types.push(json!({"name":decl.name, "line":decl.line, "shape":shape}));
        }
        Ok(Self {
            source: digest(text.as_bytes()),
            graph: RefCell::default(),
            types,
            queries: Vec::new(),
        })
    }

    pub(super) fn variable(&self, symbol: &str, ty: Ty) {
        let sort = if ty == Ty::Bool { "Prop" } else { "Int" };
        self.graph.borrow_mut().add(symbol, json!([sort, "var", symbol]));
    }

    pub(super) fn query(
        &mut self,
        number: usize,
        label: &str,
        declarations: &[(String, Ty)],
        names: &HashMap<String, String>,
        premises: &[String],
        claim: Option<&str>,
    ) -> Result<(), String> {
        let mut binders = Vec::with_capacity(declarations.len());
        for (symbol, ty) in declarations {
            let (sort, index) = match ty {
                Ty::Named(index) => ("Int", Some(*index)),
                Ty::Bool => ("Bool", None),
                Ty::Literal => return Err("typed VC binder requires a declared type".into()),
            };
            let name = names.get(symbol).ok_or("typed VC binder missing source identity")?;
            binders.push(json!({"symbol":symbol, "source":name, "sort":sort, "type":index}));
        }
        let graph = self.graph.get_mut();
        let premises = premises
            .iter()
            .map(|p| graph.formula(p))
            .collect::<Result<Vec<_>, _>>()?;
        let goal = claim.map(|p| graph.formula(p)).transpose()?;
        let kind = if claim.is_some() { "forall" } else { "exists" };
        self.queries
            .push(json!({"id":number, "label":label, "kind":kind, "binders":binders,
                                 "premises":premises, "goal":goal}));
        Ok(())
    }

    pub(super) fn solved(&mut self, script: &str, declarations: &[(String, Ty)], model: &str) -> Result<(), String> {
        let row = self.queries.last_mut().ok_or("missing typed VC")?;
        row["query_sha256"] = json!(digest(script.as_bytes()));
        if row["kind"] == "exists" {
            let entries = model_entries(model);
            let mut values = Vec::with_capacity(declarations.len());
            if entries.len() != declarations.len() {
                return Err("incomplete typed VC witness".into());
            }
            let mut by_symbol: HashMap<_, _> = entries.into_iter().collect();
            for (name, ty) in declarations {
                let value = by_symbol.remove(name).ok_or("missing typed VC witness binding")?;
                values.push(if *ty == Ty::Bool {
                    Value::Bool(value.parse().map_err(|_| "non-boolean typed VC witness")?)
                } else {
                    Value::from(value.parse::<i64>().map_err(|_| "non-integer typed VC witness")?)
                });
            }
            row["witness"] = Value::Array(values);
        }
        Ok(())
    }

    pub(super) fn publish(self, root: &Path) -> Result<(), String> {
        if self.queries.is_empty() {
            return Err("no typed VC obligations".into());
        }
        let graph = self.graph.into_inner();
        let compiler = compiler_digest().map_err(|e| e.to_string())?;
        let temp = root.join("typed-vc.partial");
        let mut out = io::BufWriter::new(File::create_new(&temp).map_err(|e| e.to_string())?);
        let mut manifest = json!({
            "schema": "ral.typed-vc.v1", "source_sha256": self.source,
            "compiler_sha256": compiler, "lock_sha256": digest(include_bytes!("../../Cargo.lock"))
        });
        manifest["types"] = Value::Array(self.types);
        manifest["nodes"] = Value::Array(graph.nodes);
        manifest["queries"] = Value::Array(self.queries);
        serde_json::to_writer(&mut out, &manifest).map_err(|e| e.to_string())?;
        out.flush().map_err(|e| e.to_string())?;
        fs::rename(temp, root.join("typed-vc.json")).map_err(|e| e.to_string())
    }
}

impl Solver {
    pub(super) fn app(&self, op: &str, left: &str, right: Option<&str>) -> String {
        let term = match right {
            Some(r) => format!("({op} {left} {r})"),
            None => format!("({op} {left})"),
        };
        if let Some(export) = &self.evidence {
            export.graph.borrow_mut().application(&term, op, left, right);
        }
        term
    }

    pub(super) fn ite(&self, condition: &str, yes: &str, no: &str, ty: Ty) -> String {
        let term = format!("(ite {condition} {yes} {no})");
        if let Some(export) = &self.evidence {
            let sort = if ty == Ty::Bool { "Prop" } else { "Int" };
            export.graph.borrow_mut().conditional(&term, condition, yes, no, sort);
        }
        term
    }

    pub(super) fn number(&self, value: i64) -> String {
        if value < 0 && self.evidence.is_some() {
            self.app("-", &value.unsigned_abs().to_string(), None)
        } else {
            super::numeral(value)
        }
    }
}
