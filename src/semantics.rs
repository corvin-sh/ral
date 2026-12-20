//! Executable small-step specification of the original RAL profile. This
//! model is independent of the SQLite adapter; its state transition is atomic
//! by definition. It is NOT itself evidence that native SQLite refines it.
//! Input decoding/authentication and transport framing are prerequisites:
//! operations here receive typed decoded scalars and an established subject.
#![allow(dead_code)]
use crate::ast::*;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Scalar(i64),
    Bool(bool),
    Variant {
        ty: String,
        case: String,
        payload: Option<Box<Value>>,
    },
}

// Public executable-model failures predate the program-specific Lean
// certificate. Guard carries the short RAL label here; the proof-facing
// contract reasons encode the full emitted panic label. Neither maps a
// native panic or redacted HTTP error to this enum.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    Missing,
    AlreadyExists,
    Forbidden,
    KeyConflict,
    Guard(String),
    Arithmetic,
    InvalidValue,
    InvalidSource,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Identity {
    pub table: String,
    pub id: i64,
    pub transition: String,
    pub arguments: Vec<i64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub identity: Identity,
    pub response: Vec<i64>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Durable {
    pub rows: BTreeMap<(String, i64), Vec<i64>>,
    pub ledger: BTreeMap<String, Entry>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Delivery {
    Normal,
    AbortBeforeCommit,
    LoseResponseAfterCommit,
    /// A failed COMMIT is reported without success; either durable branch is
    /// possible. The bool describes the model state, not caller knowledge.
    UnknownCommit(bool),
}

impl Delivery {
    fn committed(self) -> bool {
        match self {
            Self::Normal | Self::LoseResponseAfterCommit => true,
            Self::AbortBeforeCommit => false,
            Self::UnknownCommit(committed) => committed,
        }
    }

    fn response(self, success: Outcome) -> Option<Outcome> {
        match self {
            Self::Normal => Some(success),
            Self::UnknownCommit(_) => Some(Outcome::CommitUnknown),
            Self::AbortBeforeCommit | Self::LoseResponseAfterCommit => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Created(Vec<i64>),
    Applied(Vec<i64>),
    Fresh(Vec<i64>),
    Replay(Vec<i64>),
    Rejected(Failure),
    CommitUnknown,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Observation {
    pub committed: bool,
    pub response: Option<Outcome>,
}

/// Result of one applied operation: outcome, idempotency entry to record, new row.
type Applied = (Outcome, Option<(String, Entry)>, Option<Vec<i64>>);

pub struct Semantics<'a> {
    program: &'a Program,
}

impl<'a> Semantics<'a> {
    // The executable model covers the original scalar and closed-sum
    // transition profile. Scalar certificates independently reify the
    // supported Bool/i64/closed-enum pure-function subset.
    pub fn new(program: &'a Program) -> Result<Self, Failure> {
        let Program {
            types,
            functions,
            tables,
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
        } = program;
        let model = Self { program };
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
            return Err(Failure::InvalidSource);
        }
        for ty in types {
            match &ty.shape {
                TypeShape::Range { .. } | TypeShape::Enum(_) | TypeShape::Option(_) | TypeShape::Result { .. } => (),
                TypeShape::Decimal { .. }
                | TypeShape::BigInt { .. }
                | TypeShape::Text { .. }
                | TypeShape::Bytes { .. }
                | TypeShape::Secret { .. }
                | TypeShape::Record { .. }
                | TypeShape::Variant(_)
                | TypeShape::Collection { .. } => return Err(Failure::InvalidSource),
            }
        }
        for function in functions {
            let Function {
                name: _,
                params: _,
                result: _,
                requires,
                ensures,
                body,
                line: _,
            } = function;
            if !model.supported(body)
                || requires.iter().any(|r| !model.supported(&r.expr))
                || ensures.iter().any(|r| !model.supported(&r.expr))
            {
                return Err(Failure::InvalidSource);
            }
        }
        for table in tables {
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
                invariants,
                transitions,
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
                || invariants.iter().any(|rule| !model.supported(&rule.expr))
            {
                return Err(Failure::InvalidSource);
            }
            for transition in transitions {
                let Transition {
                    name: _,
                    keyed: _,
                    fence,
                    params: _,
                    requires,
                    ensures: _,
                    assignments,
                    line: _,
                } = transition;
                if fence.is_some()
                    || requires.iter().any(|guard| !model.supported(&guard.expr))
                    || assignments.iter().any(|assignment| !model.supported(&assignment.value))
                {
                    return Err(Failure::InvalidSource);
                }
            }
        }
        Ok(model)
    }

    fn nullary_variant(&self, value: &Expr, case: &str) -> bool {
        let ExprKind::Var(name) = &value.kind else {
            return false;
        };
        self.program.types.iter().any(|decl| {
            decl.name == *name
                && match &decl.shape {
                    TypeShape::Enum(cases) => cases.iter().any(|candidate| candidate == case),
                    TypeShape::Option(_) => case == "None",
                    _ => false,
                }
        })
    }

    fn supported(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Var(_) => true,
            ExprKind::Variant { payload, .. } => payload.as_deref().is_none_or(|expr| self.supported(expr)),
            ExprKind::Member { value, field } => self.nullary_variant(value, field),
            ExprKind::Unary { expr, .. } => self.supported(expr),
            ExprKind::Binary { left, right, .. } => self.supported(left) && self.supported(right),
            ExprKind::Call { args, .. } => args.iter().all(|expr| self.supported(expr)),
            ExprKind::If { condition, yes, no } => {
                self.supported(condition) && self.supported(yes) && self.supported(no)
            }
            ExprKind::Match { value, arms } => {
                self.supported(value) && arms.iter().all(|arm| self.supported(&arm.value))
            }
            ExprKind::Record { .. }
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
        }
    }

    fn table(&self, name: &str) -> Result<&Table, Failure> {
        self.program
            .tables
            .iter()
            .find(|t| t.name == name)
            .ok_or(Failure::InvalidSource)
    }

    fn decode(&self, ty: &str, n: i64) -> Result<Value, Failure> {
        if ty == "Bool" {
            return match n {
                0 => Ok(Value::Bool(false)),
                1 => Ok(Value::Bool(true)),
                _ => Err(Failure::InvalidValue),
            };
        }
        match &self
            .program
            .types
            .iter()
            .find(|t| t.name == ty)
            .ok_or(Failure::InvalidSource)?
            .shape
        {
            TypeShape::Range { min, max } if (*min..=*max).contains(&n) => Ok(Value::Scalar(n)),
            TypeShape::Enum(cases) if n >= 0 && (n as usize) < cases.len() => Ok(Value::Variant {
                ty: ty.to_owned(),
                case: cases[n as usize].clone(),
                payload: None,
            }),
            _ => Err(Failure::InvalidValue),
        }
    }

    fn encode(&self, ty: &str, v: Value) -> Result<i64, Failure> {
        match v {
            Value::Bool(b) if ty == "Bool" => Ok(i64::from(b)),
            Value::Scalar(n) => match self.decode(ty, n)? {
                Value::Scalar(_) => Ok(n),
                _ => Err(Failure::InvalidValue),
            },
            Value::Variant {
                ty: t,
                case,
                payload: None,
            } if ty == t => {
                match &self
                    .program
                    .types
                    .iter()
                    .find(|decl| decl.name == ty)
                    .ok_or(Failure::InvalidSource)?
                    .shape
                {
                    TypeShape::Enum(cases) => cases
                        .iter()
                        .position(|c| c == &case)
                        .map(|n| n as i64)
                        .ok_or(Failure::InvalidValue),
                    _ => Err(Failure::InvalidValue),
                }
            }
            _ => Err(Failure::InvalidValue),
        }
    }

    fn bool(v: Value) -> Result<bool, Failure> {
        if let Value::Bool(b) = v {
            Ok(b)
        } else {
            Err(Failure::InvalidSource)
        }
    }

    fn int(v: Value) -> Result<i64, Failure> {
        if let Value::Scalar(n) = v {
            Ok(n)
        } else {
            Err(Failure::InvalidSource)
        }
    }

    fn checked(n: i128) -> Result<Value, Failure> {
        i64::try_from(n).map(Value::Scalar).map_err(|_| Failure::Arithmetic)
    }

    pub fn expression(&self, e: &Expr, env: &BTreeMap<String, Value>) -> Result<Value, Failure> {
        match &e.kind {
            ExprKind::Int(n) => Ok(Value::Scalar(*n)),
            ExprKind::Bool(b) => Ok(Value::Bool(*b)),
            ExprKind::Var(name) => env.get(name).cloned().ok_or(Failure::InvalidSource),
            ExprKind::Member { value, field } => {
                let ExprKind::Var(ty) = &value.kind else {
                    return Err(Failure::InvalidSource);
                };
                if !self.nullary_variant(value, field) {
                    return Err(Failure::InvalidSource);
                }
                Ok(Value::Variant {
                    ty: ty.clone(),
                    case: field.clone(),
                    payload: None,
                })
            }
            ExprKind::Variant { ty, case, payload } => {
                let decl = self
                    .program
                    .types
                    .iter()
                    .find(|d| &d.name == ty)
                    .ok_or(Failure::InvalidSource)?;
                match &decl.shape {
                    TypeShape::Enum(cases) if payload.is_none() && cases.contains(case) => Ok(Value::Variant {
                        ty: ty.clone(),
                        case: case.clone(),
                        payload: None,
                    }),
                    TypeShape::Option(inner) if case == "Some" && payload.is_some() => {
                        let value = self.expression(payload.as_ref().ok_or(Failure::InvalidSource)?, env)?;
                        self.encode(inner, value.clone())?;
                        Ok(Value::Variant {
                            ty: ty.clone(),
                            case: case.clone(),
                            payload: Some(Box::new(value)),
                        })
                    }
                    TypeShape::Option(_) if case == "None" && payload.is_none() => Ok(Value::Variant {
                        ty: ty.clone(),
                        case: case.clone(),
                        payload: None,
                    }),
                    TypeShape::Result { ok, err } if payload.is_some() && matches!(case.as_str(), "Ok" | "Err") => {
                        let value = self.expression(payload.as_ref().ok_or(Failure::InvalidSource)?, env)?;
                        self.encode(if case == "Ok" { ok } else { err }, value.clone())?;
                        Ok(Value::Variant {
                            ty: ty.clone(),
                            case: case.clone(),
                            payload: Some(Box::new(value)),
                        })
                    }
                    _ => Err(Failure::InvalidSource),
                }
            }
            ExprKind::Unary { op, expr } => match op {
                UnaryOp::Neg => Self::checked(-(Self::int(self.expression(expr, env)?)? as i128)),
                UnaryOp::Not => Ok(Value::Bool(!Self::bool(self.expression(expr, env)?)?)),
            },
            ExprKind::Binary { op, left, right } => {
                let a = self.expression(left, env)?;
                // Short-circuit avoids evaluating an unsafe unselected operand.
                if *op == BinaryOp::And && !Self::bool(a.clone())? {
                    return Ok(Value::Bool(false));
                }
                if *op == BinaryOp::Or && Self::bool(a.clone())? {
                    return Ok(Value::Bool(true));
                }
                let b = self.expression(right, env)?;
                match op {
                    BinaryOp::Add => Self::checked(Self::int(a)? as i128 + Self::int(b)? as i128),
                    BinaryOp::Sub => Self::checked(Self::int(a)? as i128 - Self::int(b)? as i128),
                    BinaryOp::Mul => Self::checked(Self::int(a)? as i128 * Self::int(b)? as i128),
                    BinaryOp::Lt => Ok(Value::Bool(Self::int(a)? < Self::int(b)?)),
                    BinaryOp::Le => Ok(Value::Bool(Self::int(a)? <= Self::int(b)?)),
                    BinaryOp::Gt => Ok(Value::Bool(Self::int(a)? > Self::int(b)?)),
                    BinaryOp::Ge => Ok(Value::Bool(Self::int(a)? >= Self::int(b)?)),
                    BinaryOp::Eq => Ok(Value::Bool(a == b)),
                    BinaryOp::Ne => Ok(Value::Bool(a != b)),
                    BinaryOp::And => Ok(Value::Bool(Self::bool(a)? && Self::bool(b)?)),
                    BinaryOp::Or => Ok(Value::Bool(Self::bool(a)? || Self::bool(b)?)),
                }
            }
            ExprKind::If { condition, yes, no } => self.expression(
                if Self::bool(self.expression(condition, env)?)? {
                    yes
                } else {
                    no
                },
                env,
            ),
            ExprKind::Match { value, arms } => {
                let Value::Variant { ty, case, payload } = self.expression(value, env)? else {
                    return Err(Failure::InvalidSource);
                };
                let arm = arms
                    .iter()
                    .find(|a| a.ty == ty && a.case == case)
                    .ok_or(Failure::InvalidSource)?;
                let mut scoped = env.clone();
                if let Some(name) = &arm.binding {
                    scoped.insert(name.clone(), *payload.ok_or(Failure::InvalidSource)?);
                } else if payload.is_some() {
                    return Err(Failure::InvalidSource);
                }
                self.expression(&arm.value, &scoped)
            }
            ExprKind::Call { name, args } => {
                let f = self
                    .program
                    .functions
                    .iter()
                    .find(|f| &f.name == name)
                    .ok_or(Failure::InvalidSource)?;
                if args.len() != f.params.len() {
                    return Err(Failure::InvalidSource);
                }
                let mut scoped = BTreeMap::new();
                // Evaluate every argument in source order, even those not used
                // in the body or in a requirement; failure stops the call.
                for (arg, param) in args.iter().zip(&f.params) {
                    let value = self.expression(arg, env)?;
                    if param.ty != "Bool"
                        && !matches!(
                            self.program.types.iter().find(|t| t.name == param.ty).map(|t| &t.shape),
                            Some(TypeShape::Option(_) | TypeShape::Result { .. })
                        )
                    {
                        self.encode(&param.ty, value.clone())?;
                    }
                    scoped.insert(param.name.clone(), value);
                }
                for requirement in &f.requires {
                    if !Self::bool(self.expression(&requirement.expr, &scoped)?)? {
                        return Err(Failure::Guard(requirement.name.clone()));
                    }
                }
                let value = self.expression(&f.body, &scoped)?;
                scoped.insert("result".to_owned(), value.clone());
                for postcondition in &f.ensures {
                    if !Self::bool(self.expression(&postcondition.expr, &scoped)?)? {
                        return Err(Failure::Guard(postcondition.name.clone()));
                    }
                }
                Ok(value)
            }
            ExprKind::Record { .. }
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
            | ExprKind::CollectionOp { .. } => Err(Failure::InvalidSource),
        }
    }

    fn row_env(&self, table: &Table, row: &[i64]) -> Result<BTreeMap<String, Value>, Failure> {
        if row.len() != table.fields.len() {
            return Err(Failure::InvalidValue);
        }
        let mut env = BTreeMap::new();
        for (field, n) in table.fields.iter().zip(row) {
            env.insert(format!("row.{}", field.name), self.decode(&field.ty, *n)?);
        }
        for invariant in &table.invariants {
            if !Self::bool(self.expression(&invariant.expr, &env)?)? {
                return Err(Failure::InvalidValue);
            }
        }
        Ok(env)
    }

    /// Guards execute in order; each assignment evaluates against *old* row.
    /// No assignment is published if any expression or invariant fails.
    fn apply(&self, table: &Table, transition: &Transition, old: &[i64], args: &[i64]) -> Result<Vec<i64>, Failure> {
        let mut env = self.row_env(table, old)?;
        if args.len() != transition.params.len() {
            return Err(Failure::InvalidValue);
        }
        for (field, n) in transition.params.iter().zip(args) {
            env.insert(field.name.clone(), self.decode(&field.ty, *n)?);
        }
        for guard in &transition.requires {
            if !Self::bool(self.expression(&guard.expr, &env)?)? {
                return Err(Failure::Guard(guard.name.clone()));
            }
        }
        let mut next = old.to_vec();
        for (i, field) in table.fields.iter().enumerate() {
            if let Some(assignment) = transition.assignments.iter().find(|a| a.field == field.name) {
                if table.owner.as_ref() == Some(&field.name) {
                    return Err(Failure::InvalidSource);
                }
                next[i] = self.encode(&field.ty, self.expression(&assignment.value, &env)?)?;
            }
        }
        self.row_env(table, &next)?;
        Ok(next)
    }

    fn authorize(table: &Table, row: &[i64], principal: Option<i64>) -> Result<(), Failure> {
        if row.len() != table.fields.len() {
            return Err(Failure::InvalidValue);
        }
        if let Some(owner) = &table.owner {
            let index = table
                .fields
                .iter()
                .position(|f| &f.name == owner)
                .ok_or(Failure::InvalidSource)?;
            if Some(row[index]) != principal {
                return Err(Failure::Forbidden);
            }
        }
        Ok(())
    }

    pub fn create(
        &self,
        state: &mut Durable,
        table_name: &str,
        id: i64,
        row: Vec<i64>,
        principal: Option<i64>,
        delivery: Delivery,
    ) -> Result<Observation, Failure> {
        let table = self.table(table_name)?;
        if id < 0 {
            return Err(Failure::InvalidValue);
        }
        let key = (table_name.to_owned(), id);
        if let Some(old) = state.rows.get(&key) {
            Self::authorize(table, old, principal)?;
            return Err(Failure::AlreadyExists);
        }
        Self::authorize(table, &row, principal)?;
        self.row_env(table, &row)?;
        if !delivery.committed() {
            return Ok(Observation {
                committed: false,
                response: delivery.response(Outcome::Created(row)),
            });
        }
        state.rows.insert(key, row.clone());
        Ok(Observation {
            committed: true,
            response: delivery.response(Outcome::Created(row)),
        })
    }

    pub fn transition(
        &self,
        state: &mut Durable,
        identity: Identity,
        key: Option<&str>,
        principal: Option<i64>,
        delivery: Delivery,
    ) -> Observation {
        let operation = (|| -> Result<Applied, Failure> {
            if identity.id < 0 {
                return Err(Failure::InvalidValue);
            }
            let table = self.table(&identity.table)?;
            let action = table
                .transitions
                .iter()
                .find(|t| t.name == identity.transition)
                .ok_or(Failure::InvalidSource)?;
            if action.keyed != key.is_some() {
                return Err(Failure::InvalidSource);
            }
            let target = (identity.table.clone(), identity.id);
            // Owned replay checks the CURRENT owner before looking at the ledger.
            let owned_row = if table.owner.is_some() {
                let row = state.rows.get(&target).ok_or(Failure::Missing)?;
                self.row_env(table, row)?;
                Self::authorize(table, row, principal)?;
                Some(row)
            } else {
                None
            };
            if let Some(key) = key {
                if let Some(previous) = state.ledger.get(key) {
                    return if previous.identity == identity {
                        Ok((Outcome::Replay(previous.response.clone()), None, None))
                    } else {
                        Err(Failure::KeyConflict)
                    };
                }
            }
            let row = match owned_row {
                Some(row) => row,
                None => state.rows.get(&target).ok_or(Failure::Missing)?,
            };
            let next = self.apply(table, action, row, &identity.arguments)?;
            let receipt = key.map(|key| {
                (
                    key.to_owned(),
                    Entry {
                        identity: identity.clone(),
                        response: next.clone(),
                    },
                )
            });
            let outcome = if key.is_some() {
                Outcome::Fresh(next.clone())
            } else {
                Outcome::Applied(next.clone())
            };
            Ok((outcome, receipt, Some(next)))
        })();
        match operation {
            Err(reason) => Observation {
                committed: false,
                response: Some(Outcome::Rejected(reason)),
            },
            Ok((outcome, receipt, next)) => {
                if !delivery.committed() {
                    return Observation {
                        committed: false,
                        response: delivery.response(outcome),
                    };
                }
                if let Some(next) = next {
                    state.rows.insert((identity.table, identity.id), next);
                }
                if let Some((key, receipt)) = receipt {
                    state.ledger.insert(key, receipt);
                }
                Observation {
                    committed: true,
                    response: delivery.response(outcome),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fixture() -> Program {
        crate::parser::parse(include_str!("../examples/keyed-counter.ral")).unwrap()
    }
    fn identity(delta: i64) -> Identity {
        Identity {
            table: "Counter".into(),
            id: 1,
            transition: "add".into(),
            arguments: vec![delta],
        }
    }

    #[test]
    fn create_guard_simultaneous_and_keyed_history() {
        let program = fixture();
        let model = Semantics::new(&program).unwrap();
        let mut state = Durable::default();
        model
            .create(&mut state, "Counter", 1, vec![3, 1], None, Delivery::Normal)
            .unwrap();
        let first = model.transition(&mut state, identity(4), Some("k"), None, Delivery::Normal);
        assert_eq!(first.response, Some(Outcome::Fresh(vec![7, 1])));
        let disable = Identity {
            transition: "disable".into(),
            arguments: vec![],
            ..identity(0)
        };
        assert_eq!(
            model
                .transition(&mut state, disable, None, None, Delivery::Normal)
                .response,
            Some(Outcome::Applied(vec![7, 0]))
        );
        assert_eq!(
            model
                .transition(&mut state, identity(4), Some("k"), None, Delivery::Normal)
                .response,
            Some(Outcome::Replay(vec![7, 1]))
        );
        assert_eq!(
            model
                .transition(&mut state, identity(5), Some("k"), None, Delivery::Normal)
                .response,
            Some(Outcome::Rejected(Failure::KeyConflict))
        );
        assert_eq!(state.rows.get(&("Counter".into(), 1)), Some(&vec![7, 0]));
        assert_eq!(state.ledger.len(), 1);
    }

    #[test]
    fn abort_lost_reply_and_failure_leave_atomic_history() {
        let program = fixture();
        let model = Semantics::new(&program).unwrap();
        let mut state = Durable::default();
        assert!(
            !model
                .create(&mut state, "Counter", 1, vec![5, 1], None, Delivery::AbortBeforeCommit)
                .unwrap()
                .committed
        );
        assert!(state.rows.is_empty());
        model
            .create(&mut state, "Counter", 1, vec![5, 1], None, Delivery::Normal)
            .unwrap();
        assert_eq!(
            model
                .transition(&mut state, identity(1_000_000), Some("x"), None, Delivery::Normal)
                .response,
            Some(Outcome::Rejected(Failure::Guard("room".into())))
        );
        assert!(state.ledger.is_empty());
        assert!(
            !model
                .transition(&mut state, identity(2), Some("k"), None, Delivery::AbortBeforeCommit)
                .committed
        );
        assert!(state.ledger.is_empty());
        let lost = model.transition(
            &mut state,
            identity(2),
            Some("k"),
            None,
            Delivery::LoseResponseAfterCommit,
        );
        assert!(lost.committed && lost.response.is_none());
        assert_eq!(
            model
                .transition(&mut state, identity(2), Some("k"), None, Delivery::Normal)
                .response,
            Some(Outcome::Replay(vec![7, 1]))
        );
        let prior = state.clone();
        let unknown_abort = model.transition(
            &mut state,
            identity(1),
            Some("uncertain"),
            None,
            Delivery::UnknownCommit(false),
        );
        assert_eq!(
            unknown_abort,
            Observation {
                committed: false,
                response: Some(Outcome::CommitUnknown)
            }
        );
        assert_eq!(state, prior);
        let unknown_commit = model.transition(
            &mut state,
            identity(1),
            Some("uncertain"),
            None,
            Delivery::UnknownCommit(true),
        );
        assert_eq!(
            unknown_commit,
            Observation {
                committed: true,
                response: Some(Outcome::CommitUnknown)
            }
        );
        assert_eq!(
            model
                .transition(&mut state, identity(1), Some("uncertain"), None, Delivery::Normal)
                .response,
            Some(Outcome::Replay(vec![8, 1]))
        );
    }
    #[test]
    fn simultaneous_swap_and_checked_lazy_arithmetic() {
        let source = crate::parser::parse(
            r#"
            type N = Int[0, 100];
            table Pair {
                left: N;
                right: N;
                transition swap() {
                    set left = row.right;
                    set right = row.left;
                }
            }
        "#,
        )
        .unwrap();
        let model = Semantics::new(&source).unwrap();
        let mut state = Durable::default();
        model
            .create(&mut state, "Pair", 4, vec![3, 7], None, Delivery::Normal)
            .unwrap();
        let identity = Identity {
            table: "Pair".into(),
            id: 4,
            transition: "swap".into(),
            arguments: vec![],
        };
        assert_eq!(
            model
                .transition(&mut state, identity, None, None, Delivery::Normal)
                .response,
            Some(Outcome::Applied(vec![7, 3]))
        );

        let arithmetic = crate::parser::parse(
            r#"
            type N = Int[0, 9223372036854775807];
            fn check(x: N) -> Bool { x == 0 || x + 1 > 0 }
        "#,
        )
        .unwrap();
        let model = Semantics::new(&arithmetic).unwrap();
        let expr = &arithmetic.functions[0].body;
        let mut env = BTreeMap::new();
        env.insert("x".to_owned(), Value::Scalar(0));
        assert_eq!(model.expression(expr, &env), Ok(Value::Bool(true)));
        env.insert("x".to_owned(), Value::Scalar(i64::MAX));
        assert_eq!(model.expression(expr, &env), Err(Failure::Arithmetic));
    }
    #[test]
    fn pure_contracts_and_unused_failing_argument_preserve_eager_calls() {
        let program = crate::parser::parse(
            r#"
            type N = Int[0, 9223372036854775807];
            fn ignored(a: N, b: N) -> N {
                require positive: a > 0;
                ensure same: result == a;
                a
            }
            fn overflow() -> N { 9223372036854775807 + 1 }
            fn eager() -> N { ignored(1, overflow()) }
            fn denied() -> N { ignored(0, 1) }
            fn lazy() -> Bool { false && overflow() > 0 }
            fn badpost(x: N) -> N { ensure higher: result > x; x }
            fn failedpost() -> N { badpost(1) }
        "#,
        )
        .unwrap();
        let model = Semantics::new(&program).unwrap();
        let empty = BTreeMap::new();
        assert_eq!(
            model.expression(&program.functions[2].body, &empty),
            Err(Failure::Arithmetic)
        );
        assert_eq!(
            model.expression(&program.functions[3].body, &empty),
            Err(Failure::Guard("positive".to_owned()))
        );
        assert_eq!(
            model.expression(&program.functions[4].body, &empty),
            Ok(Value::Bool(false))
        );
        assert_eq!(
            model.expression(&program.functions[6].body, &empty),
            Err(Failure::Guard("higher".to_owned()))
        );
    }
    #[test]
    fn ordered_failures_do_not_evaluate_later_contracts_or_unused_arguments() {
        let program = crate::parser::parse(
            r#"
            type N = Int[0, 9223372036854775807];
            fn check(a: N, b: N) -> N {
                require first: a > 0;
                require second: b > 0;
                ensure post_first: result > 0;
                ensure post_second: result > 1;
                a
            }
            fn overflow() -> N { 9223372036854775807 + 1 }
            fn first() -> N { check(0, 0) }
            fn second() -> N { check(1, 0) }
            fn eager() -> N { check(0, overflow()) }
            fn lazy() -> Bool { false && eager() > 0 }
            fn post_first() -> N { check(1, 1) }
            fn masked() -> N {
                require early: false;
                require later: overflow() > 0;
                0
            }
            fn masked_call() -> N { masked() }
        "#,
        )
        .unwrap();
        let model = Semantics::new(&program).unwrap();
        let env = BTreeMap::new();
        let cases = [
            (2, Err(Failure::Guard("first".into()))),
            (3, Err(Failure::Guard("second".into()))),
            (4, Err(Failure::Arithmetic)),
            (5, Ok(Value::Bool(false))),
            (6, Err(Failure::Guard("post_second".into()))),
            (8, Err(Failure::Guard("early".into()))),
        ];
        for (index, expected) in cases {
            assert_eq!(model.expression(&program.functions[index].body, &env), expected);
        }
        // A false first postcondition masks later checks; unlike the source
        // expression model, native code panics with the declared function name.
        let failed = crate::parser::parse(
            r#"
            type N = Int[0, 10];
            fn post(x: N) -> N {
                ensure first: result > 1;
                ensure second: result > 2;
                x
            }
            fn call() -> N { post(1) }
        "#,
        )
        .unwrap();
        let model = Semantics::new(&failed).unwrap();
        assert_eq!(
            model.expression(&failed.functions[1].body, &env),
            Err(Failure::Guard("first".into()))
        );
    }

    #[test]
    fn nullary_variants_preserve_enum_contracts_and_option_absence() {
        let program = crate::parser::parse(
            r#"
            enum State { Open, Closed }
            type Maybe = Option[State];
            fn close(state: State) -> State {
                require open: state != State.Closed;
                ensure closed: result == State.Closed;
                State.Closed
            }
            fn accepted() -> State { close(State.Open) }
            fn denied() -> State { close(State.Closed) }
            fn absent() -> Maybe { Maybe.None }
        "#,
        )
        .unwrap();
        let model = Semantics::new(&program).unwrap();
        let empty = BTreeMap::new();
        assert_eq!(
            model.expression(&program.functions[1].body, &empty),
            Ok(Value::Variant {
                ty: "State".into(),
                case: "Closed".into(),
                payload: None
            })
        );
        assert_eq!(
            model.expression(&program.functions[2].body, &empty),
            Err(Failure::Guard("open".into()))
        );
        assert_eq!(
            model.expression(&program.functions[3].body, &empty),
            Ok(Value::Variant {
                ty: "Maybe".into(),
                case: "None".into(),
                payload: None
            })
        );
    }

    #[test]
    fn owned_replay_requires_current_owner_and_does_not_consume_denied_key() {
        let program = crate::parser::parse(
            r#"
            type Owner = Int[0, 100];
            type Count = Int[0, 10];
            table Private {
                owner: Owner;
                count: Count;
                owned by owner;
                keyed transition add(q: Count) {
                    require room: q <= 10 - row.count;
                    set count = row.count + q;
                }
            }
        "#,
        )
        .unwrap();
        let model = Semantics::new(&program).unwrap();
        let mut state = Durable::default();
        assert_eq!(
            model.create(&mut state, "Private", 1, vec![1, 0], Some(2), Delivery::Normal),
            Err(Failure::Forbidden)
        );
        assert!(state.rows.is_empty());
        model
            .create(&mut state, "Private", 1, vec![1, 0], Some(1), Delivery::Normal)
            .unwrap();
        let identity = Identity {
            table: "Private".into(),
            id: 1,
            transition: "add".into(),
            arguments: vec![3],
        };
        assert_eq!(
            model
                .transition(&mut state, identity.clone(), Some("k"), Some(1), Delivery::Normal)
                .response,
            Some(Outcome::Fresh(vec![1, 3]))
        );
        assert_eq!(
            model
                .transition(&mut state, identity.clone(), Some("k"), Some(2), Delivery::Normal)
                .response,
            Some(Outcome::Rejected(Failure::Forbidden))
        );
        assert_eq!(state.ledger.len(), 1);
        assert_eq!(
            model
                .transition(&mut state, identity, Some("k"), Some(1), Delivery::Normal)
                .response,
            Some(Outcome::Replay(vec![1, 3]))
        );
    }
    #[test]
    fn original_abstract_model_rejects_unmodeled_source_before_execution() {
        for source in [
            "enum State { Open } fn invalid() -> State { State.Missing }",
            "type N = Decimal[2, 0, 100];",
            "type N = Int[0, 10]; fn f() -> N { narrow[N](1) }",
            "type N = Int[0, 10]; table T { version 1; amount: N; }",
            "type N = Int[0, 10]; table T { audit; amount: N; }",
            "type N = Int[0, 10]; table T { tenant by tenant_id; tenant_id: N; }",
            "type N = Int[0, 10]; coordinator Leader { permit role 0; } table T { owned by owner_id; tenant by owner_id; owner_id: N; fenced Leader transition add(n: N) { set owner_id = n; } }",
            "type N = Int[0, 10]; transaction transfer_rows(a: T, b: T)(n: N) { set a.amount = n; }",
        ] {
            let program = crate::parser::parse(source).unwrap();
            assert!(matches!(Semantics::new(&program), Err(Failure::InvalidSource)), "{source}");
        }
    }
}
