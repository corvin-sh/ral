//! Support for generated native entry blocks, not a source/Code interpreter.
//! Backend premises: correct Rust/LLVM/library execution and sufficient physical
//! heap, stack, address space, and representable host collection lengths. Physical
//! exhaustion/panics are NOT P0 resource outcomes. Adapter traversals and owned
//! data cleanup use explicit worklists, as do dynamic P0 calls, folds and loops.
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};
use serde_json::{json, Value as Json};
use std::io::{self, BufWriter, Write};
use std::sync::{Arc, LazyLock, OnceLock};

pub type Nat = BigUint;
pub type Val = Arc<Value>;
pub type Entry = fn(&mut Vm);

pub enum MemoryPolicy { KeepReached, RollbackOnFailure }

pub fn nat(text: &str) -> Nat {
    parse_nat(text).expect("backend invariant: generated natural is decimal")
}
fn parse_nat(text: &str) -> Result<Nat, String> {
    if text.is_empty() || !text.bytes().all(|c| c.is_ascii_digit()) {
        return Err("expected a nonnegative decimal integer".into());
    }
    Nat::parse_bytes(text.as_bytes(), 10).ok_or_else(|| "invalid natural".into())
}

pub struct Index {
    native: usize,
    put_cost: Nat,
}
impl Index {
    pub fn decimal(text: &str) -> Self {
        let n = nat(text);
        let native = n.to_usize().expect("backend representation limit: static address exceeds usize");
        Self { native, put_cost: n + 2u32 }
    }
}

pub enum Shape {
    Constant,
    Recursive,
    Sum(&'static Shape, &'static Shape),
    Product(&'static Shape, &'static Shape),
}

enum Node {
    Unit,
    Nat(Arc<Nat>),
    Pair(Val, Val),
    Left(Val),
    Right(Val),
    Roll(Val),
}
pub struct Value {
    node: Node,
    literal_cells: OnceLock<Nat>,
}
impl Value {
    fn new(node: Node) -> Val { Arc::new(Self { node, literal_cells: OnceLock::new() }) }
    pub fn unit() -> Val {
        static UNIT: LazyLock<Val> = LazyLock::new(|| Value::new(Node::Unit));
        Arc::clone(&UNIT)
    }
    pub fn nat(text: &str) -> Val { Self::number(Arc::new(nat(text))) }
    fn number(n: Arc<Nat>) -> Val { Self::new(Node::Nat(n)) }
    pub fn pair(a: Val, b: Val) -> Val { Self::new(Node::Pair(a, b)) }
    pub fn left(v: Val) -> Val { Self::new(Node::Left(v)) }
    pub fn right(v: Val) -> Val { Self::new(Node::Right(v)) }
    pub fn roll(v: Val) -> Val { Self::new(Node::Roll(v)) }
    fn cells(&self) -> &Nat {
        self.literal_cells.get_or_init(|| {
            let mut cells = Nat::zero();
            let mut pending = vec![self];
            while let Some(value) = pending.pop() {
                cells += 1u32;
                match &value.node {
                    Node::Pair(a, b) => { pending.push(a); pending.push(b); }
                    Node::Left(v) | Node::Right(v) | Node::Roll(v) => pending.push(v),
                    Node::Unit | Node::Nat(_) => {}
                }
            }
            cells
        })
    }
}

impl Drop for Value {
    fn drop(&mut self) {
        fn children(node: Node, pending: &mut Vec<Val>) {
            match node {
                Node::Pair(a, b) => { pending.push(a); pending.push(b); }
                Node::Left(v) | Node::Right(v) | Node::Roll(v) => pending.push(v),
                Node::Unit | Node::Nat(_) => {}
            }
        }
        let mut pending = Vec::new();
        children(std::mem::replace(&mut self.node, Node::Unit), &mut pending);
        while let Some(value) = pending.pop() {
            // A shared child is left to its last owner; a unique child is
            // emptied before its destructor runs. This also handles shared DAGs.
            if let Some(mut value) = Arc::into_inner(value) {
                children(std::mem::replace(&mut value.node, Node::Unit), &mut pending);
            }
        }
    }
}

// Shared immutable list tails retain environments across continuation frames.
// A write rebuilds only the address prefix, sharing the unchanged memory suffix.
#[derive(Clone, Default)]
struct Env(Option<Arc<Link>>);
struct Link { value: Val, tail: Env }
impl Env {
    fn cons(&self, value: Val) -> Self {
        Self(Some(Arc::new(Link { value, tail: self.clone() })))
    }
    fn get(&self, index: usize) -> Option<Val> {
        let mut cursor = self.0.as_deref();
        for _ in 0..index { cursor = cursor?.tail.0.as_deref(); }
        Some(Arc::clone(&cursor?.value))
    }
    fn update(&self, index: usize, value: Val) -> Option<Self> {
        let mut prefix = Vec::new();
        let mut cursor = self.0.as_deref();
        for _ in 0..index {
            let link = cursor?;
            prefix.push(Arc::clone(&link.value));
            cursor = link.tail.0.as_deref();
        }
        let mut result = cursor?.tail.cons(value);
        for prior in prefix.into_iter().rev() { result = result.cons(prior); }
        Some(result)
    }
    fn from_values(values: Vec<Val>) -> Self {
        let mut result = Self::default();
        for value in values.into_iter().rev() { result = result.cons(value); }
        result
    }
    fn json_values(&self) -> Vec<Json> {
        let mut values = Vec::new();
        let mut cursor = self.0.as_deref();
        while let Some(link) = cursor {
            values.push(value_json(&link.value));
            cursor = link.tail.0.as_deref();
        }
        values
    }
}
impl Drop for Env {
    fn drop(&mut self) {
        let mut cursor = self.0.take();
        while let Some(link) = cursor {
            match Arc::into_inner(link) {
                Some(mut link) => cursor = link.tail.0.take(),
                None => break,
            }
        }
    }
}
struct World { memory: Env, events_rev: Env }

enum Frame {
    Bind(Env, Entry),
    Successor,
    PairFirst(Env, Entry),
    PairSecond(Val),
    First,
    Second,
    Left,
    Right,
    Cases(Env, Entry, Entry),
    NatCount(Env, Entry, Entry),
    NatInitial(Arc<Nat>, Env, Entry),
    NatNext(Arc<Nat>, Arc<Nat>, Env, Entry),
    Roll,
    Unroll,
    Fold(&'static Shape, Env, Entry),
    FoldApply(Env, Entry),
    MapPair(&'static Shape, &'static Shape, Val, Env, Entry),
    Call(Entry),
    Put(&'static Index),
    Emit,
}
enum Control {
    Enter(Entry),
    Return(Val),
    Loop(Arc<Nat>, Arc<Nat>, Val, Env, Entry),
    Map(&'static Shape, &'static Shape, Val, Env, Entry),
    Halted,
}
enum Finish {
    Success(Val),
    Failure(&'static Nat),
    Resource(&'static str),
    Backend(String),
    IoFailure { error: io::Error, attempted: Val },
}
pub struct Vm {
    control: Control,
    env: Env,
    frames: Vec<Frame>,
    world: World,
    steps: Nat,
    cells: Nat,
    finish: Option<Finish>,
    publisher: Option<BufWriter<std::fs::File>>,
}
impl Vm {
    fn refuse(&mut self, resource: &'static str) {
        self.finish = Some(Finish::Resource(resource));
        self.control = Control::Halted;
    }
    fn stuck(&mut self, reason: &str) {
        self.finish = Some(Finish::Backend(reason.into()));
        self.control = Control::Halted;
    }
    fn charge(&mut self, cost: &Nat) -> bool {
        if cost > &self.cells { self.refuse("cells"); false }
        else { self.cells -= cost; true }
    }
    fn charge_small(&mut self, cost: u32) -> bool {
        if self.cells.to_u32().is_some_and(|available| available < cost) {
            self.refuse("cells"); false
        } else { self.cells -= cost; true }
    }
    fn enter_with(&mut self, entry: Entry, frame: Frame) {
        if self.charge_small(1) {
            self.frames.push(frame);
            self.control = Control::Enter(entry);
        }
    }
    pub fn load(&mut self, index: &'static Index) {
        match self.env.get(index.native) {
            Some(value) => self.control = Control::Return(value),
            None => self.stuck("invalid compiled environment address"),
        }
    }
    pub fn literal(&mut self, value: &'static Val) {
        if self.charge(value.cells()) { self.control = Control::Return(Arc::clone(value)); }
    }
    pub fn bind(&mut self, value: Entry, body: Entry) {
        self.enter_with(value, Frame::Bind(self.env.clone(), body));
    }
    pub fn successor(&mut self, value: Entry) { self.enter_with(value, Frame::Successor); }
    pub fn pair(&mut self, first: Entry, second: Entry) {
        self.enter_with(first, Frame::PairFirst(self.env.clone(), second));
    }
    pub fn first(&mut self, value: Entry) { self.enter_with(value, Frame::First); }
    pub fn second(&mut self, value: Entry) { self.enter_with(value, Frame::Second); }
    pub fn left(&mut self, value: Entry) { self.enter_with(value, Frame::Left); }
    pub fn right(&mut self, value: Entry) { self.enter_with(value, Frame::Right); }
    pub fn cases(&mut self, value: Entry, left: Entry, right: Entry) {
        self.enter_with(value, Frame::Cases(self.env.clone(), left, right));
    }
    pub fn nat_fold(&mut self, count: Entry, initial: Entry, body: Entry) {
        self.enter_with(count, Frame::NatCount(self.env.clone(), initial, body));
    }
    pub fn roll(&mut self, value: Entry) { self.enter_with(value, Frame::Roll); }
    pub fn unroll(&mut self, value: Entry) { self.enter_with(value, Frame::Unroll); }
    pub fn fold(&mut self, layout: &'static Shape, value: Entry, body: Entry) {
        self.enter_with(value, Frame::Fold(layout, self.env.clone(), body));
    }
    pub fn call(&mut self, function: Entry, argument: Entry) {
        self.enter_with(argument, Frame::Call(function));
    }
    pub fn get(&mut self, index: &'static Index) {
        match self.world.memory.get(index.native) {
            Some(value) => self.control = Control::Return(value),
            None => self.stuck("invalid compiled memory address"),
        }
    }
    pub fn put(&mut self, index: &'static Index, value: Entry) {
        self.enter_with(value, Frame::Put(index));
    }
    pub fn emit(&mut self, value: Entry) { self.enter_with(value, Frame::Emit); }
    pub fn fail(&mut self, code: &'static Nat) { self.finish = Some(Finish::Failure(code)); }

    fn returning(&mut self, value: Val) {
        // Cost refusal happens before even popping a frame, and in particular
        // before constructing or publishing any changed world.
        let admitted = match self.frames.last().expect("nonempty return continuation") {
            Frame::Put(index) => {
                let cost = &index.put_cost;
                if cost > &self.cells { false } else { self.cells -= cost; true }
            }
            Frame::Emit => self.charge_small(2),
            Frame::First | Frame::Second | Frame::NatInitial(..) |
            Frame::NatNext(..) | Frame::Unroll => true,
            _ => self.charge_small(1),
        };
        if !admitted { self.refuse("cells"); return; }
        match self.frames.pop().expect("nonempty return continuation") {
            Frame::Bind(env, body) | Frame::FoldApply(env, body) => {
                self.env = env.cons(value); self.control = Control::Enter(body);
            }
            Frame::Successor => match &value.node {
                Node::Nat(n) => self.control = Control::Return(Value::number(Arc::new(n.as_ref() + 1u32))),
                _ => self.stuck("successor expected Nat"),
            },
            Frame::PairFirst(env, rhs) => {
                self.env = env; self.frames.push(Frame::PairSecond(value));
                self.control = Control::Enter(rhs);
            }
            Frame::PairSecond(lhs) => self.control = Control::Return(Value::pair(lhs, value)),
            Frame::First => match &value.node {
                Node::Pair(a, _) => self.control = Control::Return(Arc::clone(a)),
                _ => self.stuck("first expected product"),
            },
            Frame::Second => match &value.node {
                Node::Pair(_, b) => self.control = Control::Return(Arc::clone(b)),
                _ => self.stuck("second expected product"),
            },
            Frame::Left => self.control = Control::Return(Value::left(value)),
            Frame::Right => self.control = Control::Return(Value::right(value)),
            Frame::Cases(env, left, right) => match &value.node {
                Node::Left(v) => { self.env = env.cons(Arc::clone(v)); self.control = Control::Enter(left); }
                Node::Right(v) => { self.env = env.cons(Arc::clone(v)); self.control = Control::Enter(right); }
                _ => self.stuck("cases expected sum"),
            },
            Frame::NatCount(env, initial, body) => match &value.node {
                Node::Nat(n) => {
                    self.env = env.clone();
                    self.frames.push(Frame::NatInitial(Arc::clone(n), env, body));
                    self.control = Control::Enter(initial);
                }
                _ => self.stuck("nat_fold expected Nat count"),
            },
            Frame::NatInitial(count, env, body) => {
                static ZERO: LazyLock<Arc<Nat>> = LazyLock::new(|| Arc::new(Nat::zero()));
                self.control = Control::Loop(count, Arc::clone(&ZERO), value, env, body);
            }
            Frame::NatNext(remaining, index, env, body) => {
                self.control = Control::Loop(remaining, index, value, env, body);
            }
            Frame::Roll => self.control = Control::Return(Value::roll(value)),
            Frame::Unroll => match &value.node {
                Node::Roll(v) => self.control = Control::Return(Arc::clone(v)),
                _ => self.stuck("unroll expected recursive value"),
            },
            Frame::Fold(root, env, body) => match &value.node {
                Node::Roll(v) => {
                    self.frames.push(Frame::FoldApply(env.clone(), body));
                    self.control = Control::Map(root, root, Arc::clone(v), env, body);
                }
                _ => self.stuck("fold expected recursive value"),
            },
            Frame::MapPair(root, rhs, right_value, env, body) => {
                self.frames.push(Frame::PairSecond(value));
                self.control = Control::Map(root, rhs, right_value, env, body);
            }
            Frame::Call(function) => {
                self.env = Env::default().cons(value); self.control = Control::Enter(function);
            }
            Frame::Put(index) => match self.world.memory.update(index.native, value) {
                Some(memory) => {
                    self.world.memory = memory;
                    self.control = Control::Return(Value::unit());
                }
                None => self.stuck("invalid compiled write address"),
            },
            Frame::Emit => {
                if let Some(publisher) = self.publisher.as_mut() {
                    let publication = write_value_json(publisher, &value)
                        .and_then(|()| publisher.write_all(b"\n"))
                        .and_then(|()| publisher.flush());
                    if let Err(error) = publication {
                        // A failed write/flush can already have delivered bytes.
                        // Disassemble without flushing: BufWriter::drop must not retry.
                        let publisher = self.publisher.take().expect("active publisher");
                        drop(publisher.into_parts());
                        self.finish = Some(Finish::IoFailure { error, attempted: value });
                        self.control = Control::Halted;
                        return;
                    }
                }
                self.world.events_rev = self.world.events_rev.cons(value);
                self.control = Control::Return(Value::unit());
            }
        }
    }
    fn looping(&mut self, remaining: Arc<Nat>, index: Arc<Nat>, value: Val, env: Env, body: Entry) {
        if remaining.is_zero() { self.control = Control::Return(value); }
        else if self.charge_small(4) {
            let next_remaining = Arc::new(remaining.as_ref() - 1u32);
            let next_index = Arc::new(index.as_ref() + 1u32);
            self.env = env.cons(value).cons(Value::number(index));
            self.frames.push(Frame::NatNext(next_remaining, next_index, env, body));
            self.control = Control::Enter(body);
        }
    }
    fn mapping(&mut self, root: &'static Shape, shape: &'static Shape, value: Val, env: Env, body: Entry) {
        match shape {
            Shape::Constant => self.control = Control::Return(value),
            _ if !self.charge_small(1) => {}
            Shape::Recursive => {
                self.frames.push(Frame::Fold(root, env, body));
                self.control = Control::Return(value);
            }
            Shape::Sum(left, right) => match &value.node {
                Node::Left(v) => {
                    self.frames.push(Frame::Left);
                    self.control = Control::Map(root, left, Arc::clone(v), env, body);
                }
                Node::Right(v) => {
                    self.frames.push(Frame::Right);
                    self.control = Control::Map(root, right, Arc::clone(v), env, body);
                }
                _ => self.stuck("shape sum expected sum value"),
            },
            Shape::Product(left, right) => match &value.node {
                Node::Pair(a, b) => {
                    self.frames.push(Frame::MapPair(root, right, Arc::clone(b), env.clone(), body));
                    self.control = Control::Map(root, left, Arc::clone(a), env, body);
                }
                _ => self.stuck("shape product expected product value"),
            },
        }
    }
    fn execute(&mut self) {
        while self.finish.is_none() {
            // Machine.execute recognizes return/done even with zero steps.
            if let Control::Return(value) = &self.control {
                if self.frames.is_empty() {
                    self.finish = Some(Finish::Success(Arc::clone(value)));
                    break;
                }
            }
            if self.steps.is_zero() { self.refuse("steps"); break; }
            self.steps -= 1u32;
            match std::mem::replace(&mut self.control, Control::Halted) {
                Control::Enter(entry) => entry(self),
                Control::Return(value) => self.returning(value),
                Control::Loop(n, i, value, env, body) => self.looping(n, i, value, env, body),
                Control::Map(root, shape, value, env, body) => self.mapping(root, shape, value, env, body),
                Control::Halted => self.stuck("generated block did not select a control transition"),
            }
        }
    }
}

// The adapter has a type/positive-description grammar, never a term grammar.
struct Ty(TyNode);
enum TyNode { Unit, Nat, Sum(Arc<Ty>, Arc<Ty>), Pair(Arc<Ty>, Arc<Ty>), Mu(Arc<Desc>) }
struct Desc(DescNode);
enum DescNode { Constant(Arc<Ty>), Recursive, Sum(Arc<Desc>, Arc<Desc>), Pair(Arc<Desc>, Arc<Desc>) }
enum SchemaOwned { Type(Arc<Ty>), Layout(Arc<Desc>) }
enum SchemaNode { Type(TyNode), Layout(DescNode) }
#[derive(Clone, Copy)]
enum SchemaRef<'a> { Type(&'a Ty), Layout(&'a Desc) }

fn drop_schema(node: SchemaNode) {
    fn children(node: SchemaNode, pending: &mut Vec<SchemaOwned>) {
        match node {
            SchemaNode::Type(TyNode::Sum(a, b) | TyNode::Pair(a, b)) => {
                pending.push(SchemaOwned::Type(a)); pending.push(SchemaOwned::Type(b));
            }
            SchemaNode::Type(TyNode::Mu(d)) => pending.push(SchemaOwned::Layout(d)),
            SchemaNode::Layout(DescNode::Constant(t)) => pending.push(SchemaOwned::Type(t)),
            SchemaNode::Layout(DescNode::Sum(a, b) | DescNode::Pair(a, b)) => {
                pending.push(SchemaOwned::Layout(a)); pending.push(SchemaOwned::Layout(b));
            }
            _ => {}
        }
    }
    let mut pending = Vec::new();
    children(node, &mut pending);
    while let Some(node) = pending.pop() {
        match node {
            SchemaOwned::Type(t) => if let Some(mut t) = Arc::into_inner(t) {
                children(SchemaNode::Type(std::mem::replace(&mut t.0, TyNode::Unit)), &mut pending);
            },
            SchemaOwned::Layout(d) => if let Some(mut d) = Arc::into_inner(d) {
                children(SchemaNode::Layout(std::mem::replace(&mut d.0, DescNode::Recursive)), &mut pending);
            },
        }
    }
}
impl Drop for Ty {
    fn drop(&mut self) { drop_schema(SchemaNode::Type(std::mem::replace(&mut self.0, TyNode::Unit))); }
}
impl Drop for Desc {
    fn drop(&mut self) { drop_schema(SchemaNode::Layout(std::mem::replace(&mut self.0, DescNode::Recursive))); }
}
impl PartialEq for Ty {
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(SchemaRef::Type(self), SchemaRef::Type(other))];
        while let Some((left, right)) = pending.pop() {
            match (left, right) {
                (SchemaRef::Type(a), SchemaRef::Type(b)) => match (&a.0, &b.0) {
                    (TyNode::Unit, TyNode::Unit) | (TyNode::Nat, TyNode::Nat) => {}
                    (TyNode::Sum(a, b), TyNode::Sum(c, d)) |
                    (TyNode::Pair(a, b), TyNode::Pair(c, d)) => {
                        pending.push((SchemaRef::Type(b), SchemaRef::Type(d)));
                        pending.push((SchemaRef::Type(a), SchemaRef::Type(c)));
                    }
                    (TyNode::Mu(a), TyNode::Mu(b)) => pending.push((SchemaRef::Layout(a), SchemaRef::Layout(b))),
                    _ => return false,
                },
                (SchemaRef::Layout(a), SchemaRef::Layout(b)) => match (&a.0, &b.0) {
                    (DescNode::Recursive, DescNode::Recursive) => {}
                    (DescNode::Constant(a), DescNode::Constant(b)) => pending.push((SchemaRef::Type(a), SchemaRef::Type(b))),
                    (DescNode::Sum(a, b), DescNode::Sum(c, d)) |
                    (DescNode::Pair(a, b), DescNode::Pair(c, d)) => {
                        pending.push((SchemaRef::Layout(b), SchemaRef::Layout(d)));
                        pending.push((SchemaRef::Layout(a), SchemaRef::Layout(c)));
                    }
                    _ => return false,
                },
                _ => return false,
            }
        }
        true
    }
}
impl Eq for Ty {}

fn type_of(json: &Json) -> Result<Arc<Ty>, String> {
    enum Work<'a> { Type(&'a Json), Layout(&'a Json), TypeBuild(&'a str), LayoutBuild(&'a str) }
    let unit = || Arc::new(Ty(TyNode::Unit));
    let mut pending = vec![Work::Type(json)];
    let mut types = Vec::new();
    let mut layouts = Vec::new();
    while let Some(work) = pending.pop() {
        match work {
            Work::Type(json) => {
                match json.as_str() {
                    Some("Unit") => { types.push(unit()); continue; }
                    Some("Nat") => { types.push(Arc::new(Ty(TyNode::Nat))); continue; }
                    Some("Bool") => { types.push(Arc::new(Ty(TyNode::Sum(unit(), unit())))); continue; }
                    _ => {}
                }
                let a = json.as_array().ok_or("invalid P0 type")?;
                match (a.first().and_then(Json::as_str), a.len()) {
                    (Some(tag @ ("Sum" | "Pair")), 3) => {
                        pending.push(Work::TypeBuild(tag));
                        pending.push(Work::Type(&a[2])); pending.push(Work::Type(&a[1]));
                    }
                    (Some("Mu"), 2) => {
                        pending.push(Work::TypeBuild("Mu")); pending.push(Work::Layout(&a[1]));
                    }
                    (Some(tag @ ("Option" | "List" | "Tree")), 2) => {
                        pending.push(Work::TypeBuild(tag)); pending.push(Work::Type(&a[1]));
                    }
                    _ => return Err("invalid P0 type".into()),
                }
            }
            Work::Layout(json) => {
                if json.as_str() == Some("Rec") {
                    layouts.push(Arc::new(Desc(DescNode::Recursive))); continue;
                }
                let a = json.as_array().ok_or("invalid positive description")?;
                match (a.first().and_then(Json::as_str), a.len()) {
                    (Some("Const"), 2) => {
                        pending.push(Work::LayoutBuild("Const")); pending.push(Work::Type(&a[1]));
                    }
                    (Some(tag @ ("Sum" | "Pair")), 3) => {
                        pending.push(Work::LayoutBuild(tag));
                        pending.push(Work::Layout(&a[2])); pending.push(Work::Layout(&a[1]));
                    }
                    _ => return Err("invalid positive description".into()),
                }
            }
            Work::TypeBuild(tag) => {
                let node = match tag {
                    "Mu" => TyNode::Mu(layouts.pop().expect("visited layout")),
                    "Sum" | "Pair" => {
                        let b = types.pop().expect("visited second type");
                        let a = types.pop().expect("visited first type");
                        if tag == "Sum" { TyNode::Sum(a, b) } else { TyNode::Pair(a, b) }
                    }
                    "Option" => TyNode::Sum(unit(), types.pop().expect("visited option type")),
                    "List" | "Tree" => {
                        let element = types.pop().expect("visited element type");
                        let rec = Arc::new(Desc(DescNode::Recursive));
                        let tail = if tag == "Tree" {
                            Arc::new(Desc(DescNode::Pair(Arc::clone(&rec), rec)))
                        } else { rec };
                        TyNode::Mu(Arc::new(Desc(DescNode::Sum(
                            Arc::new(Desc(DescNode::Constant(unit()))),
                            Arc::new(Desc(DescNode::Pair(Arc::new(Desc(DescNode::Constant(element))), tail))),
                        ))))
                    }
                    _ => unreachable!("type construction tag"),
                };
                types.push(Arc::new(Ty(node)));
            }
            Work::LayoutBuild(tag) => {
                let node = if tag == "Const" {
                    DescNode::Constant(types.pop().expect("visited constant type"))
                } else {
                    let b = layouts.pop().expect("visited second layout");
                    let a = layouts.pop().expect("visited first layout");
                    if tag == "Sum" { DescNode::Sum(a, b) } else { DescNode::Pair(a, b) }
                };
                layouts.push(Arc::new(Desc(node)));
            }
        }
    }
    Ok(types.pop().expect("visited root type"))
}

// Canonical schema construction and comparison share the same shallow view;
// aliases are accepted on world input but never in the compiled schema.
fn schema_parts<'a>(schema: SchemaRef<'a>) -> (&'static str, Option<SchemaRef<'a>>, Option<SchemaRef<'a>>) {
    match schema {
        SchemaRef::Type(t) => match &t.0 {
            TyNode::Unit => ("Unit", None, None), TyNode::Nat => ("Nat", None, None),
            TyNode::Sum(a, b) => ("Sum", Some(SchemaRef::Type(a)), Some(SchemaRef::Type(b))),
            TyNode::Pair(a, b) => ("Pair", Some(SchemaRef::Type(a)), Some(SchemaRef::Type(b))),
            TyNode::Mu(d) => ("Mu", Some(SchemaRef::Layout(d)), None),
        },
        SchemaRef::Layout(d) => match &d.0 {
            DescNode::Recursive => ("Rec", None, None),
            DescNode::Constant(t) => ("Const", Some(SchemaRef::Type(t)), None),
            DescNode::Sum(a, b) => ("Sum", Some(SchemaRef::Layout(a)), Some(SchemaRef::Layout(b))),
            DescNode::Pair(a, b) => ("Pair", Some(SchemaRef::Layout(a)), Some(SchemaRef::Layout(b))),
        },
    }
}
fn canonical_type(json: &Json, ty: &Ty) -> bool {
    let mut pending = vec![(json, SchemaRef::Type(ty))];
    while let Some((json, schema)) = pending.pop() {
        let (tag, first, second) = schema_parts(schema);
        if let Some(first) = first {
            let Some(array) = json.as_array() else { return false; };
            if array.len() != if second.is_some() { 3 } else { 2 } ||
                array[0].as_str() != Some(tag) { return false; }
            pending.push((&array[1], first));
            if let Some(second) = second { pending.push((&array[2], second)); }
        } else if json.as_str() != Some(tag) { return false; }
    }
    true
}
fn type_json(ty: &Ty) -> Json {
    enum Work<'a> { Visit(SchemaRef<'a>), Assemble(&'static str, usize) }
    let mut pending = vec![Work::Visit(SchemaRef::Type(ty))];
    let mut values = Vec::new();
    while let Some(work) = pending.pop() {
        match work {
            Work::Visit(schema) => {
                let (tag, first, second) = schema_parts(schema);
                if let Some(first) = first {
                    pending.push(Work::Assemble(tag, if second.is_some() { 2 } else { 1 }));
                    if let Some(second) = second { pending.push(Work::Visit(second)); }
                    pending.push(Work::Visit(first));
                } else { values.push(json!(tag)); }
            }
            Work::Assemble(tag, count) => {
                let mut array = Vec::with_capacity(count + 1);
                array.push(json!(tag)); array.extend(values.drain(values.len() - count..));
                values.push(Json::Array(array));
            }
        }
    }
    values.pop().expect("visited root type")
}
fn number_json(n: &Nat) -> Json {
    Json::Number(n.to_string().parse().expect("BigUint decimal must be a JSON number"))
}
fn json_nat(text: &str) -> Result<Nat, String> {
    // Match JsonNumber.getNat?, not a lossy floating-point conversion:
    // 1.0 is fractional representation; 1.0e1 has exponent zero.
    let (mantissa, exponent) = match text.find(['e', 'E']) {
        Some(i) => (&text[..i], &text[i + 1..]),
        None => (text, "0"),
    };
    let negative = mantissa.starts_with('-');
    let unsigned = mantissa.strip_prefix('-').unwrap_or(mantissa);
    let (whole, fraction) = unsigned.split_once('.').unwrap_or((unsigned, ""));
    let mut digits = String::with_capacity(whole.len() + fraction.len());
    digits.push_str(whole);
    digits.push_str(fraction);
    let mut value = parse_nat(&digits)?;
    if negative && !value.is_zero() { return Err("natural number expected".into()); }
    let negative_exp = exponent.starts_with('-');
    let exp = parse_nat(exponent.trim_start_matches(['+', '-']))?;
    let fraction_digits = Nat::from(fraction.len());
    let mut shift = if negative_exp {
        if !exp.is_zero() || !fraction_digits.is_zero() {
            return Err("natural number expected (fractional representation)".into());
        }
        Nat::zero()
    } else {
        if exp < fraction_digits {
            return Err("natural number expected (fractional representation)".into());
        }
        exp - fraction_digits
    };
    if value.is_zero() { return Ok(value); }
    let mut power = Nat::from(10u32);
    while !shift.is_zero() {
        if shift.bit(0) { value *= &power; }
        shift >>= 1usize;
        if !shift.is_zero() { power = &power * &power; }
    }
    Ok(value)
}
fn value_of(json: &Json) -> Result<Val, String> {
    enum Work<'a> { Visit(&'a Json), Pair, Left, Right, Roll }
    let mut pending = vec![Work::Visit(json)];
    let mut values = Vec::new();
    while let Some(work) = pending.pop() {
        match work {
            Work::Visit(json) => {
                if json.as_str() == Some("unit") { values.push(Value::unit()); continue; }
                let a = json.as_array().ok_or("invalid P0 value")?;
                match (a.first().and_then(Json::as_str), a.len()) {
                    (Some("nat"), 2) => {
                        let n = a[1].as_number().ok_or("Nat value must be a JSON number")?;
                        values.push(Value::number(Arc::new(json_nat(&n.to_string())?)));
                    }
                    (Some("pair"), 3) => {
                        pending.push(Work::Pair);
                        pending.push(Work::Visit(&a[2]));
                        pending.push(Work::Visit(&a[1]));
                    }
                    (Some(tag @ ("left" | "right" | "roll")), 2) => {
                        pending.push(match tag {
                            "left" => Work::Left, "right" => Work::Right, _ => Work::Roll,
                        });
                        pending.push(Work::Visit(&a[1]));
                    }
                    _ => return Err("invalid P0 value".into()),
                }
            }
            Work::Pair => {
                let b = values.pop().expect("visited second value");
                let a = values.pop().expect("visited first value");
                values.push(Value::pair(a, b));
            }
            Work::Left | Work::Right | Work::Roll => {
                let value = values.pop().expect("visited child value");
                values.push(match work {
                    Work::Left => Value::left(value),
                    Work::Right => Value::right(value),
                    _ => Value::roll(value),
                });
            }
        }
    }
    Ok(values.pop().expect("visited root value"))
}
fn value_json(value: &Value) -> Json {
    enum Work<'a> { Visit(&'a Value), Assemble(&'static str, usize) }
    let mut pending = vec![Work::Visit(value)];
    let mut values = Vec::new();
    while let Some(work) = pending.pop() {
        match work {
            Work::Visit(value) => match &value.node {
                Node::Unit => values.push(json!("unit")),
                Node::Nat(n) => values.push(Json::Array(vec![json!("nat"), number_json(n)])),
                Node::Pair(a, b) => {
                    pending.push(Work::Assemble("pair", 2));
                    pending.push(Work::Visit(b)); pending.push(Work::Visit(a));
                }
                Node::Left(v) | Node::Right(v) | Node::Roll(v) => {
                    let tag = match &value.node {
                        Node::Left(_) => "left", Node::Right(_) => "right", _ => "roll",
                    };
                    pending.push(Work::Assemble(tag, 1)); pending.push(Work::Visit(v));
                }
            },
            Work::Assemble(tag, count) => {
                let mut array = Vec::with_capacity(count + 1);
                array.push(json!(tag));
                array.extend(values.drain(values.len() - count..));
                values.push(Json::Array(array));
            }
        }
    }
    values.pop().expect("visited root value")
}
// Borrow the existing value: publication does not build a second JSON/value tree.
fn write_value_json(writer: &mut impl Write, value: &Value) -> io::Result<()> {
    enum Work<'a> { Value(&'a Value), Bytes(&'static [u8]) }
    let mut pending = vec![Work::Value(value)];
    while let Some(work) = pending.pop() {
        match work {
            Work::Bytes(bytes) => writer.write_all(bytes)?,
            Work::Value(value) => match &value.node {
                Node::Unit => writer.write_all(b"\"unit\"")?,
                Node::Nat(n) => write!(writer, "[\"nat\",{n}]")?,
                Node::Pair(a, b) => {
                    writer.write_all(b"[\"pair\",")?;
                    pending.push(Work::Bytes(b"]"));
                    pending.push(Work::Value(b)); pending.push(Work::Bytes(b","));
                    pending.push(Work::Value(a));
                }
                Node::Left(v) | Node::Right(v) | Node::Roll(v) => {
                    writer.write_all(match &value.node {
                        Node::Left(_) => b"[\"left\",",
                        Node::Right(_) => b"[\"right\",",
                        _ => b"[\"roll\",",
                    })?;
                    pending.push(Work::Bytes(b"]")); pending.push(Work::Value(v));
                }
            },
        }
    }
    Ok(())
}
fn has_type(value: &Value, ty: &Ty) -> bool {
    enum Expected<'a> { Type(&'a Ty), Layout(&'a Desc, &'a Desc) }
    let mut pending = vec![(value, Expected::Type(ty))];
    while let Some((v, expected)) = pending.pop() {
        match expected {
            Expected::Type(t) => match (&v.node, &t.0) {
                (Node::Unit, TyNode::Unit) | (Node::Nat(_), TyNode::Nat) => {}
                (Node::Left(x), TyNode::Sum(a, _)) => pending.push((x, Expected::Type(a))),
                (Node::Right(x), TyNode::Sum(_, b)) => pending.push((x, Expected::Type(b))),
                (Node::Pair(x, y), TyNode::Pair(a, b)) => {
                    pending.push((y, Expected::Type(b))); pending.push((x, Expected::Type(a)));
                }
                (Node::Roll(x), TyNode::Mu(root)) => pending.push((x, Expected::Layout(root, root))),
                _ => return false,
            },
            Expected::Layout(root, d) => match &d.0 {
                DescNode::Constant(t) => pending.push((v, Expected::Type(t))),
                DescNode::Recursive => match &v.node {
                    Node::Roll(x) => pending.push((x, Expected::Layout(root, root))),
                    _ => return false,
                },
                DescNode::Sum(a, b) => match &v.node {
                    Node::Left(x) => pending.push((x, Expected::Layout(root, a))),
                    Node::Right(x) => pending.push((x, Expected::Layout(root, b))),
                    _ => return false,
                },
                DescNode::Pair(a, b) => match &v.node {
                    Node::Pair(x, y) => {
                        pending.push((y, Expected::Layout(root, b))); pending.push((x, Expected::Layout(root, a)));
                    }
                    _ => return false,
                },
            },
        }
    }
    true
}
// serde_json owns recursive containers. Keep each independently owned tree
// guarded, including incomplete parse frames and replaced duplicate-key values.
struct OwnedJson(Json);
impl std::ops::Deref for OwnedJson {
    type Target = Json;
    fn deref(&self) -> &Json { &self.0 }
}
impl OwnedJson {
    fn take(mut self) -> Json { std::mem::replace(&mut self.0, Json::Null) }
}
impl Drop for OwnedJson {
    fn drop(&mut self) {
        let mut pending = match std::mem::replace(&mut self.0, Json::Null) {
            Json::Array(values) => values,
            Json::Object(values) => values.into_iter().map(|(_, value)| value).collect(),
            _ => return,
        };
        while let Some(value) = pending.pop() {
            match value {
                Json::Array(values) => pending.extend(values),
                Json::Object(values) => pending.extend(values.into_iter().map(|(_, value)| value)),
                _ => {}
            }
        }
    }
}

fn parse_json(text: &str) -> Result<OwnedJson, String> {
    #[derive(Clone, Copy)]
    enum State { ArrayFirst, ArrayValue, ArrayNext, ObjectFirst, ObjectKey, ObjectColon, ObjectValue, ObjectNext }
    struct Container { value: OwnedJson, state: State, key: Option<String>, start: usize, number_object: bool }
    fn scalar(text: &str, offset: &mut usize) -> Result<Json, String> {
        // Containers are handled below; serde retains authority over scalar
        // grammar, escapes, Unicode and arbitrary-precision number spelling.
        let mut stream = serde_json::Deserializer::from_str(&text[*offset..]).into_iter::<Json>();
        let value = stream.next().ok_or("empty JSON input")?.map_err(|e| e.to_string())?;
        *offset += stream.byte_offset();
        Ok(value)
    }
    let mut pending: Vec<Container> = Vec::new();
    let mut offset = 0;
    let mut completed: Option<OwnedJson> = None;
    loop {
        if let Some(value) = completed.take() {
            if let Some(parent) = pending.last_mut() {
                match &mut parent.value.0 {
                    Json::Array(array) => { array.push(value.take()); parent.state = State::ArrayNext; }
                    Json::Object(object) => {
                        let key = parent.key.take().expect("parsed object key");
                        if let Some(old) = object.insert(key, value.take()) { drop(OwnedJson(old)); }
                        parent.state = State::ObjectNext;
                    }
                    _ => unreachable!("container frame"),
                }
            } else {
                if text.as_bytes()[offset..].iter().any(|c| !matches!(c, b' ' | b'\n' | b'\r' | b'\t')) {
                    return Err("trailing JSON input".into());
                }
                return Ok(value);
            }
        }
        while matches!(text.as_bytes().get(offset), Some(b' ' | b'\n' | b'\r' | b'\t')) { offset += 1; }
        let byte = *text.as_bytes().get(offset).ok_or("unexpected end of JSON input")?;
        let state = pending.last().map(|frame| frame.state);
        let close = match state {
            Some(State::ArrayFirst | State::ArrayNext) if byte == b']' => true,
            Some(State::ObjectFirst | State::ObjectNext) if byte == b'}' => true,
            _ => false,
        };
        if close {
            offset += 1;
            let frame = pending.pop().expect("closing container");
            // Preserve serde_json's arbitrary_precision reserved-key behavior.
            // Its special visitor reads a string, not a recursive JSON value.
            completed = Some(if frame.number_object {
                OwnedJson(serde_json::from_str(&text[frame.start..offset]).map_err(|e| e.to_string())?)
            } else { frame.value });
            continue;
        }
        match state {
            Some(State::ArrayNext | State::ObjectNext) => {
                if byte != b',' { return Err("expected comma or container end".into()); }
                let frame = pending.last_mut().expect("container");
                frame.state = match state {
                    Some(State::ArrayNext) => State::ArrayValue, _ => State::ObjectKey,
                };
                offset += 1;
                continue;
            }
            Some(State::ObjectFirst | State::ObjectKey) => {
                if byte != b'"' { return Err("object key must be a string".into()); }
                let Json::String(key) = scalar(text, &mut offset)? else { unreachable!("string token"); };
                let frame = pending.last_mut().expect("object");
                if matches!(state, Some(State::ObjectFirst)) {
                    frame.number_object = key == "$serde_json::private::Number";
                }
                frame.key = Some(key); frame.state = State::ObjectColon;
                continue;
            }
            Some(State::ObjectColon) => {
                if byte != b':' { return Err("expected colon after object key".into()); }
                pending.last_mut().expect("object").state = State::ObjectValue;
                offset += 1;
                continue;
            }
            _ => {}
        }
        match byte {
            b'[' | b'{' => {
                pending.push(Container {
                    value: OwnedJson(if byte == b'[' { Json::Array(Vec::new()) } else { Json::Object(Default::default()) }),
                    state: if byte == b'[' { State::ArrayFirst } else { State::ObjectFirst },
                    key: None, start: offset, number_object: false,
                });
                offset += 1;
            }
            _ => completed = Some(OwnedJson(scalar(text, &mut offset)?)),
        }
    }
}

fn write_json(writer: &mut impl Write, json: &Json) -> io::Result<()> {
    enum Work<'a> { Value(&'a Json), Key(&'a str), Bytes(&'static [u8]) }
    let mut pending = vec![Work::Value(json)];
    while let Some(work) = pending.pop() {
        match work {
            Work::Bytes(bytes) => writer.write_all(bytes)?,
            Work::Key(key) => serde_json::to_writer(&mut *writer, key)?,
            Work::Value(value) => match value {
                Json::Array(array) => {
                    writer.write_all(b"[")?; pending.push(Work::Bytes(b"]"));
                    for (i, value) in array.iter().enumerate().rev() {
                        pending.push(Work::Value(value));
                        if i != 0 { pending.push(Work::Bytes(b",")); }
                    }
                }
                Json::Object(object) => {
                    writer.write_all(b"{")?; pending.push(Work::Bytes(b"}"));
                    for (i, (key, value)) in object.iter().enumerate().rev() {
                        pending.push(Work::Value(value)); pending.push(Work::Bytes(b":"));
                        pending.push(Work::Key(key));
                        if i != 0 { pending.push(Work::Bytes(b",")); }
                    }
                }
                _ => serde_json::to_writer(&mut *writer, value)?,
            },
        }
    }
    Ok(())
}
fn field<'a>(json: &'a Json, name: &str) -> Result<&'a Json, String> {
    json.get(name).ok_or_else(|| format!("missing field {name}"))
}
fn array<'a>(json: &'a Json, name: &str) -> Result<&'a Vec<Json>, String> {
    field(json, name)?.as_array().ok_or_else(|| format!("{name} must be an array"))
}
fn run(entry: Entry, schema_text: &str, args: &[String], policy: MemoryPolicy,
    publisher: Option<std::fs::File>) -> Result<OwnedJson, String>
{
    if args.len() != 3 { return Err("usage: ral-native WORLD.json STEPS CELLS".into()); }
    let steps = parse_nat(&args[1]).map_err(|e| format!("step budget: {e}"))?;
    let cells = parse_nat(&args[2]).map_err(|e| format!("cell budget: {e}"))?;
    let schema = parse_json(schema_text).map_err(|e| format!("compiled schema: {e}"))?;
    let store = array(&schema, "store")?.iter().map(type_of).collect::<Result<Vec<_>, _>>()?;
    let event = type_of(field(&schema, "event")?)?;
    let result = type_of(field(&schema, "result")?)?;
    // The compiler contract supplies canonical type JSON, not aliases.
    for (json, ty) in array(&schema, "store")?.iter().zip(&store) {
        if !canonical_type(json, ty) { return Err("compiled store schema is not canonical".into()); }
    }
    if !canonical_type(field(&schema, "event")?, &event) || !canonical_type(field(&schema, "result")?, &result) {
        return Err("compiled event/result schema is not canonical".into());
    }
    let text = std::fs::read_to_string(&args[0]).map_err(|e| format!("world input: {e}"))?;
    let input = parse_json(&text)?;
    let memory_json = array(&input, "memory")?;
    if memory_json.len() != store.len() { return Err("initial memory schema length mismatch".into()); }
    let mut values = Vec::with_capacity(store.len());
    for (item, expected) in memory_json.iter().zip(&store) {
        let pair = item.as_array().filter(|a| a.len() == 2).ok_or("memory entries must be [type,value]")?;
        let declared = type_of(&pair[0])?;
        if declared != *expected { return Err("initial memory type differs from compiled schema".into()); }
        let value = value_of(&pair[1])?;
        if !has_type(&value, expected) { return Err("initial memory value does not have its declared type".into()); }
        values.push(value);
    }
    if type_of(field(&input, "event")?)? != event { return Err("initial event type differs from compiled schema".into()); }
    let mut events_rev = Env::default();
    for item in array(&input, "events")? {
        let value = value_of(item)?;
        if !has_type(&value, &event) { return Err("initial event does not have its declared type".into()); }
        events_rev = events_rev.cons(value);
    }
    let mut vm = Vm {
        control: Control::Enter(entry), env: Env::default(), frames: Vec::new(),
        world: World { memory: Env::from_values(values), events_rev }, steps, cells, finish: None,
        publisher: publisher.map(BufWriter::new),
    };
    let initial_memory = match policy {
        MemoryPolicy::KeepReached => None,
        MemoryPolicy::RollbackOnFailure => Some(vm.world.memory.clone()),
    };
    vm.execute();
    if !matches!(vm.finish.as_ref(), Some(Finish::Success(_))) {
        if let Some(memory) = initial_memory { vm.world.memory = memory; }
    }
    let mut observation = match vm.finish.as_ref().expect("dispatcher must finish") {
        Finish::Success(value) => {
            if !has_type(value, &result) {
                return Ok(OwnedJson(json!({"status":"backend_error", "reason":"compiled result violates result schema"})));
            }
            let mut observation = json!({"kind":"success"});
            observation["type"] = type_json(&result);
            observation["value"] = value_json(value);
            observation
        }
        Finish::Failure(code) => json!({"kind":"failure", "code":number_json(code)}),
        Finish::Resource(kind) => json!({"kind":"resource", "resource":kind}),
        Finish::IoFailure { error, attempted } => {
            let mut observation = json!({
                "kind":"io_failure", "code":error.raw_os_error().filter(|code| *code >= 0).unwrap_or(0),
                "delivery":"unknown"
            });
            observation["attempted"] = value_json(attempted);
            observation
        }
        Finish::Backend(reason) => return Ok(OwnedJson(json!({"status":"backend_error", "reason":reason}))),
    };
    observation["memory"] = Json::Array(vm.world.memory.json_values());
    let mut events = vm.world.events_rev.json_values();
    events.reverse();
    observation["events"] = Json::Array(events);
    let status = if matches!(vm.finish.as_ref(), Some(Finish::IoFailure { .. })) {
        "environment_error"
    } else {
        "executed"
    };
    // Insert owned subtrees directly: json!'s generic to_value path recursively
    // serializes a Json expression rather than moving its containers.
    let mut output = json!({"status":status,
        "steps_left":number_json(&vm.steps), "cells_left":number_json(&vm.cells)});
    output["observation"] = observation;
    if let Some(Finish::IoFailure { error, .. }) = &vm.finish {
        output["reason"] = Json::String(error.to_string());
    }
    Ok(OwnedJson(output))
}
pub fn run_cli(entry: Entry, schema: &str) {
    let args: Vec<String> = std::env::args().skip(1).collect();
    run_cli_args(entry, schema, &args);
}
pub fn run_cli_args(entry: Entry, schema: &str, args: &[String]) {
    run_cli_effects_args(entry, schema, args, MemoryPolicy::KeepReached, None);
}
/// Optionally publish acknowledged events to an append-mode, exclusively written
/// file. The caller supplies those premises; flush is not fsync or durability,
/// and neither successful nor failed publication promises whole-record atomicity.
/// On unsuccessful execution rollback restores only memory, never credits, prior
/// logical events, or knowledge of an attempted external publication.
pub fn run_cli_effects_args(entry: Entry, schema: &str, args: &[String],
    policy: MemoryPolicy, publisher: Option<std::fs::File>)
{
    let (result, code) = match run(entry, schema, args, policy, publisher) {
        Ok(result) => {
            let code = match result["status"].as_str() {
                Some("executed") => 0,
                Some("environment_error") => 3,
                _ => 2,
            };
            (result, code)
        }
        Err(reason) => (OwnedJson(json!({"status":"adapter_error", "reason":reason})), 1),
    };
    {
        let mut stdout = io::stdout().lock();
        write_json(&mut stdout, &result).and_then(|()| stdout.write_all(b"\n"))
            .expect("writing native observation to stdout");
    }
    // process::exit does not run destructors, including on adapter/error paths.
    drop(result);
    if code != 0 { std::process::exit(code); }
}
