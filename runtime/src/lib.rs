mod auth;
mod bigint;
pub mod collection;
pub mod coordination;
pub mod stream;
pub use bigint::BigInt;
mod client_route;
pub mod crypto;
pub mod evolution;
mod http_server;
mod multi;
pub mod observability;
pub mod outbound;
mod protocol;
pub mod relational;
pub mod response_stream;
mod restore;
pub mod scope;
mod secrets;
mod security;
mod storage;
pub mod typed_value;
mod work;
pub use typed_value::TypedValue;
mod runtime_application;
pub use client_route::ClientSpec;
use runtime_application::handle_identity;
pub use runtime_application::run_application;
use rusqlite::{params_from_iter, Connection, OpenFlags, OptionalExtension};
use serde::de::{DeserializeSeed, Error as _, MapAccess, Visitor};
use serde_json::{json, Map, Value};
use std::collections::HashSet;
use std::fmt;
use std::io::Read;
use std::path::Path;
use std::time::Duration;
pub use storage::ObjectStore;
use tiny_http::{Header, Method};
pub use work::{Job, Queue, WorkEffect};

// `check` is compared by address; equal kinds share the same generated function.
#[allow(unpredictable_function_pointer_comparisons)]
#[derive(Debug, PartialEq, Eq)]
pub enum Kind {
    Int {
        min: i64,
        max: i64,
    },
    Bool,
    Enum(&'static [&'static str]),
    Decimal {
        scale: u8,
        min: i64,
        max: i64,
    },
    BigInt {
        bits: usize,
    },
    Text {
        max_bytes: usize,
    },
    Bytes {
        max_bytes: usize,
    },
    Record {
        fields: &'static [Field],
        check: Option<fn(&TypedValue) -> bool>,
    },
    Sum(&'static [Case]),
}

#[derive(Debug, PartialEq, Eq)]
pub struct Case {
    pub name: &'static str,
    pub payload: Option<&'static Kind>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Field {
    pub name: &'static str,
    pub kind: Kind,
}
#[derive(Clone, Copy)]
pub enum Check {
    Scalar(fn(&[i64]) -> bool),
    Typed(fn(&[TypedValue]) -> bool),
}
pub struct Rule {
    pub name: &'static str,
    pub check: Check,
}

#[derive(Clone, Copy)]
pub enum Apply {
    Scalar(fn(&[i64], &[i64], &mut [i64]) -> Result<(), &'static str>),
    Typed(fn(&[TypedValue], &[TypedValue], &mut [TypedValue]) -> Result<(), &'static str>),
}

pub struct Transition {
    pub name: &'static str,
    pub keyed: bool,
    pub fence: Option<&'static str>,
    pub params: &'static [Field],
    pub apply: Apply,
}
pub struct Policy {
    pub action: &'static str,
    pub role: i64,
    pub attribute: Option<(usize, i64)>,
}

#[derive(Clone, Copy)]
pub struct Table {
    pub name: &'static str,
    pub owner: Option<usize>,
    pub tenant: Option<usize>,
    pub policies: &'static [Policy],
    pub fields: &'static [Field],
    pub invariants: &'static [Rule],
    pub transitions: &'static [Transition],
}

pub struct RowBinding {
    pub name: &'static str,
    pub table: usize,
}

pub struct MultiTransition {
    pub name: &'static str,
    pub keyed: bool,
    pub rows: &'static [RowBinding],
    pub params: &'static [Field],
    pub apply: fn(&[&[i64]], &[i64], &mut [&mut [i64]]) -> Result<(), &'static str>,
}
#[derive(Clone, Copy, Debug)]
enum Principal {
    Anonymous,
    Subject(i64),
    Scoped {
        subject: i64,
        tenant: i64,
        role: i64,
        expires: Option<i64>,
        digest: [u8; 32],
    },
    Capability([u8; 32]),
    Session([u8; 32]),
}

fn protected_table(table: &Table) -> bool {
    table.owner.is_some() || table.tenant.is_some() || !table.policies.is_empty()
}
fn typed_table(table: &Table) -> bool {
    table
        .fields
        .iter()
        .any(|field| !matches!(field.kind, Kind::Int { .. } | Kind::Bool | Kind::Enum(_)))
        || table
            .transitions
            .iter()
            .any(|action| matches!(action.apply, Apply::Typed(_)))
        || table
            .invariants
            .iter()
            .any(|rule| matches!(rule.check, Check::Typed(_)))
}

pub struct Application {
    pub tables: &'static [Table],
    pub catalog: &'static relational::Catalog<'static>,
    pub queries: &'static [relational::QuerySpec],
    pub multi: &'static [MultiTransition],
    pub routes: &'static [Route],
    pub clients: &'static [ClientSpec],
    pub stores: &'static [ObjectStore],
    pub queues: &'static [Queue],
    pub jobs: &'static [Job],
    pub coordinators: &'static [coordination::Descriptor],
    pub crypto: &'static [crypto::CryptoSpec],
    pub evolutions: &'static [evolution::Evolution],
    pub retentions: &'static [evolution::Retention],
    pub observed: &'static [observability::ObservedTable],
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WireFormat {
    Json,
    Form,
    Cbor,
    Multipart,
    Base64Cbor,
}

pub struct Route {
    pub name: &'static str,
    pub table: &'static str,
    pub transition: Option<&'static str>,
    pub method: &'static str,
    pub version: u32,
    pub schema_id: &'static str,
    pub format: WireFormat,
    pub body_limit: usize,
    pub stream: bool,
    pub body: &'static [Field],
    pub query: &'static [Field],
    pub headers: &'static [Field],
}

const BODY_LIMIT: usize = 64 * 1024;
const BUSY_TIMEOUT: Duration = Duration::from_secs(2);
const OPERATIONS_TABLE: &str = "ral_internal_operations";
const OPERATIONS_SCHEMA: &str = "CREATE TABLE \"ral_internal_operations\" (\"key\" TEXT PRIMARY KEY CHECK (typeof(\"key\") = 'text' AND length(CAST(\"key\" AS BLOB)) BETWEEN 1 AND 128), \"table_name\" TEXT NOT NULL CHECK (typeof(\"table_name\") = 'text'), \"row_id\" INTEGER NOT NULL CHECK (typeof(\"row_id\") = 'integer' AND \"row_id\" >= 0), \"transition_name\" TEXT NOT NULL CHECK (typeof(\"transition_name\") = 'text'), \"params\" BLOB NOT NULL CHECK (typeof(\"params\") = 'blob'), \"output\" TEXT NOT NULL CHECK (typeof(\"output\") = 'text')) WITHOUT ROWID";
const MULTI_OPERATIONS_TABLE: &str = "ral_internal_multi_operations";
const MULTI_OPERATIONS_SCHEMA: &str = "CREATE TABLE \"ral_internal_multi_operations\" (\"key\" TEXT PRIMARY KEY CHECK (typeof(\"key\") = 'text' AND length(CAST(\"key\" AS BLOB)) BETWEEN 1 AND 128), \"transition_name\" TEXT NOT NULL CHECK (typeof(\"transition_name\") = 'text'), \"row_ids\" BLOB NOT NULL CHECK (typeof(\"row_ids\") = 'blob'), \"params\" BLOB NOT NULL CHECK (typeof(\"params\") = 'blob'), \"output\" TEXT NOT NULL CHECK (typeof(\"output\") = 'text')) WITHOUT ROWID";
const OUTBOX_TABLE: &str = "ral_internal_outbox";
const OUTBOX_SCHEMA: &str = "CREATE TABLE \"ral_internal_outbox\" (\"event_id\" TEXT PRIMARY KEY CHECK (typeof(\"event_id\") = 'text' AND length(CAST(\"event_id\" AS BLOB)) BETWEEN 1 AND 128), \"payload\" TEXT NOT NULL CHECK (typeof(\"payload\") = 'text'), \"delivered\" INTEGER NOT NULL CHECK (\"delivered\" IN (0, 1)), \"producer_subject\" INTEGER NOT NULL CHECK (\"producer_subject\" >= -1), \"producer_tenant\" INTEGER NOT NULL CHECK (\"producer_tenant\" >= -1), \"source_rows\" TEXT NOT NULL CHECK (length(\"source_rows\") > 0)) WITHOUT ROWID";
const INBOX_TABLE: &str = "ral_internal_inbox";
const INBOX_SCHEMA: &str = "CREATE TABLE \"ral_internal_inbox\" (\"event_id\" TEXT PRIMARY KEY CHECK (typeof(\"event_id\") = 'text' AND length(CAST(\"event_id\" AS BLOB)) BETWEEN 1 AND 128), \"identity\" BLOB NOT NULL CHECK (typeof(\"identity\") = 'blob'), \"output\" TEXT NOT NULL CHECK (typeof(\"output\") = 'text')) WITHOUT ROWID";
const FENCES_TABLE: &str = "ral_internal_fences";
const FENCES_SCHEMA: &str = "CREATE TABLE \"ral_internal_fences\" (\"scope\" TEXT PRIMARY KEY NOT NULL, \"cluster\" TEXT NOT NULL, \"epoch\" TEXT NOT NULL, \"revision\" INTEGER NOT NULL CHECK (\"revision\" > 0)) WITHOUT ROWID";
const AUDIT_TABLE: &str = "ral_internal_audit";
const OLD_AUDIT_SCHEMA: &str = "CREATE TABLE \"ral_internal_audit\" (\"seq\" INTEGER PRIMARY KEY CHECK (\"seq\" >= 0), \"table_name\" TEXT NOT NULL, \"row_id\" INTEGER NOT NULL CHECK (\"row_id\" >= 0), \"operation\" TEXT NOT NULL, \"subject\" INTEGER, \"old_state\" TEXT, \"new_state\" TEXT NOT NULL, \"operation_key\" TEXT)";
const AUDIT_SCHEMA: &str = "CREATE TABLE \"ral_internal_audit\" (\"seq\" INTEGER PRIMARY KEY CHECK (\"seq\" >= 0), \"table_name\" TEXT NOT NULL, \"row_id\" INTEGER NOT NULL CHECK (\"row_id\" >= 0), \"operation\" TEXT NOT NULL, \"subject\" INTEGER, \"tenant\" INTEGER CHECK (\"tenant\" >= 0), \"epoch\" INTEGER CHECK (\"epoch\" >= 0), \"old_state\" TEXT, \"new_state\" TEXT NOT NULL, \"operation_key\" TEXT)";

#[derive(Debug)]
struct Failure {
    status: u16,
    code: &'static str,
    message: String,
}

impl Failure {
    fn new(status: u16, code: &'static str, message: impl Into<String>) -> Self {
        Self {
            status,
            code,
            message: message.into(),
        }
    }

    fn internal(message: impl Into<String>) -> Self {
        Self::new(500, "internal_error", message)
    }

    fn json(&self) -> Value {
        // Failure details may contain a JSON field name, database path or
        // adapter text. Only closed runtime codes and static messages cross
        // the HTTP boundary; diagnostic detail remains local to the operator.
        let message = match self.code {
            "outcome_unknown" => "outcome unknown; inspect state before retrying",
            "deadline_exceeded" => "request deadline exceeded",
            "request_cancelled" => "request cancelled",
            "not_ready" => "declared component not ready",
            "invalid_input" => "request violates the declared input schema",
            _ => "operation failed; inspect error code",
        };
        json!({ "error": { "code": self.code, "message": message } })
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

fn database_error(error: rusqlite::Error) -> Failure {
    match &error {
        rusqlite::Error::SqliteFailure(details, _)
            if matches!(
                details.code,
                rusqlite::ErrorCode::DatabaseBusy | rusqlite::ErrorCode::DatabaseLocked
            ) =>
        {
            Failure::new(503, "database_busy", "SQLite contention; request was not committed")
        }
        rusqlite::Error::SqliteFailure(details, _) if details.code == rusqlite::ErrorCode::ConstraintViolation => {
            Failure::new(409, "constraint_conflict", "database constraint rejected the operation")
        }
        _ => Failure::internal(format!("SQLite error: {error}")),
    }
}

fn valid_identifier(name: &str) -> bool {
    let mut bytes = name.bytes();
    matches!(bytes.next(), Some(b'a'..=b'z' | b'A'..=b'Z' | b'_'))
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn validate_fields(fields: &[Field], row_fields: bool) -> Result<(), String> {
    let mut names = HashSet::new();
    for field in fields {
        if !valid_identifier(field.name)
            || !names.insert(if row_fields {
                field.name.to_ascii_lowercase()
            } else {
                field.name.to_owned()
            })
            || (row_fields && field.name.eq_ignore_ascii_case("id"))
        {
            return Err(format!("invalid or colliding field name: {}", field.name));
        }
        validate_kind(&field.kind, field.name)?;
    }
    Ok(())
}

fn validate_kind(kind: &Kind, context: &str) -> Result<(), String> {
    match kind {
        Kind::Int { min, max } | Kind::Decimal { min, max, .. } if min > max => {
            Err(format!("empty numeric domain: {context}"))
        }
        Kind::Decimal { scale, .. } if *scale > 18 => Err(format!("decimal scale exceeds i64 precision: {context}")),
        Kind::BigInt { bits } if *bits == 0 || *bits > BODY_LIMIT.saturating_mul(8) => {
            Err(format!("big integer exceeds request resource budget: {context}"))
        }
        Kind::Text { max_bytes } | Kind::Bytes { max_bytes } if *max_bytes > BODY_LIMIT => {
            Err(format!("field exceeds request body resource budget: {context}"))
        }
        Kind::Enum(cases) => {
            let mut names = HashSet::new();
            if cases.is_empty()
                || cases.len() > i64::MAX as usize
                || cases.iter().any(|case| !valid_identifier(case) || !names.insert(*case))
            {
                return Err(format!("invalid or duplicate enum case: {context}"));
            }
            Ok(())
        }
        Kind::Record { fields, .. } => validate_fields(fields, false),
        Kind::Sum(cases) => {
            let mut names = HashSet::new();
            if cases.is_empty()
                || cases
                    .iter()
                    .any(|case| !valid_identifier(case.name) || !names.insert(case.name))
            {
                return Err(format!("invalid or duplicate sum case: {context}"));
            }
            for case in *cases {
                if let Some(payload) = case.payload {
                    validate_kind(payload, case.name)?;
                }
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn validate_descriptors(tables: &[Table]) -> Result<(), String> {
    let mut names = HashSet::new();
    for table in tables {
        if !valid_identifier(table.name)
            || table.name.eq_ignore_ascii_case("ral")
            || table.name.to_ascii_lowercase().starts_with("sqlite_")
            || table.name.to_ascii_lowercase().starts_with("ral_internal_")
            || !names.insert(table.name.to_ascii_lowercase())
        {
            return Err(format!("invalid, reserved or colliding table name: {}", table.name));
        }
        validate_fields(table.fields, true)?;
        let typed = typed_table(table);
        for index in [table.owner, table.tenant].into_iter().flatten() {
            if !matches!(table.fields.get(index).map(|field| &field.kind), Some(Kind::Int { min, max }) if *min >= 0 && min <= max)
            {
                return Err(format!("invalid owner or tenant field descriptor: {}", table.name));
            }
        }
        if table.tenant.is_some() && table.owner.is_none() && table.policies.is_empty() {
            return Err(format!("tenant-only table {} requires explicit policy", table.name));
        }
        for policy in table.policies {
            if policy.role < 0
                || !matches!(policy.action, "read" | "write")
                || policy.attribute.is_some_and(|(index, value)| {
                    !matches!(
                        table.fields.get(index).map(|field| &field.kind),
                        Some(Kind::Int { min, max }) if *min <= value && value <= *max
                    )
                })
            {
                return Err(format!("invalid policy descriptor: {}", table.name));
            }
        }
        let fence = table.transitions.iter().find_map(|transition| transition.fence);
        if table
            .transitions
            .iter()
            .any(|transition| fence.is_some() && transition.fence != fence)
        {
            return Err(format!(
                "all transitions on a fenced table must use one coordinator: {}",
                table.name
            ));
        }
        let mut transitions = HashSet::new();
        for transition in table.transitions {
            if !valid_identifier(transition.name) || !transitions.insert(transition.name) {
                return Err(format!("invalid or duplicate transition: {}", transition.name));
            }
            if let Some(fence) = transition.fence {
                if !valid_identifier(fence) || !protected_table(table) {
                    return Err(format!("invalid fenced transition descriptor: {}", transition.name));
                }
            }
            validate_fields(transition.params, false)?;
            if typed != matches!(transition.apply, Apply::Typed(_))
                || (!typed
                    && transition
                        .params
                        .iter()
                        .any(|field| !matches!(field.kind, Kind::Int { .. } | Kind::Bool | Kind::Enum(_))))
            {
                return Err(format!(
                    "transition ABI differs from table: {}.{}",
                    table.name, transition.name
                ));
            }
        }
        let mut rules = HashSet::new();
        for rule in table.invariants {
            if !valid_identifier(rule.name) || !rules.insert(rule.name) {
                return Err(format!("invalid or duplicate invariant: {}", rule.name));
            }
            if typed != matches!(rule.check, Check::Typed(_)) {
                return Err(format!(
                    "invariant ABI differs from table: {}.{}",
                    table.name, rule.name
                ));
            }
        }
    }
    Ok(())
}

fn quoted(name: &str) -> String {
    // Descriptors are validated before any SQL is generated.
    format!("\"{name}\"")
}

fn bounds(kind: &Kind) -> (i64, i64) {
    match kind {
        Kind::Int { min, max } | Kind::Decimal { min, max, .. } => (*min, *max),
        Kind::Bool => (0, 1),
        Kind::Enum(cases) => (0, cases.len() as i64 - 1),
        _ => panic!("non-scalar kind requires typed row adapter"),
    }
}

fn canonical_schema(table: &Table) -> String {
    let mut sql = format!(
        "CREATE TABLE {} (\"id\" INTEGER PRIMARY KEY CHECK (\"id\" >= 0)",
        quoted(table.name)
    );
    for field in table.fields {
        let name = quoted(field.name);
        match &field.kind {
            Kind::Int { .. } | Kind::Bool | Kind::Enum(_) | Kind::Decimal { .. } => {
                let (min, max) = bounds(&field.kind);
                sql.push_str(&format!(", {name} INTEGER NOT NULL CHECK (typeof({name}) = 'integer' AND {name} >= {min} AND {name} <= {max})"));
            }
            Kind::Text { max_bytes } => sql.push_str(&format!(", {name} TEXT NOT NULL CHECK (typeof({name}) = 'text' AND length(CAST({name} AS BLOB)) <= {max_bytes})")),
            Kind::Bytes { max_bytes } => sql.push_str(&format!(", {name} BLOB NOT NULL CHECK (typeof({name}) = 'blob' AND length({name}) <= {max_bytes})")),
            Kind::BigInt { bits } => sql.push_str(&format!(", {name} BLOB NOT NULL CHECK (typeof({name}) = 'blob' AND length({name}) <= {})", bits.saturating_mul(4).saturating_add(1))),
            Kind::Record { .. } | Kind::Sum(_) => sql.push_str(&format!(", {name} BLOB NOT NULL CHECK (typeof({name}) = 'blob' AND length({name}) <= {BODY_LIMIT})")),
        }
    }
    sql.push(')');
    sql
}

struct TableSql {
    select: String,
    exists: String,
    insert: String,
    update: Option<String>,
}

impl TableSql {
    fn new(table: &Table) -> Self {
        let name = quoted(table.name);
        let mut columns = String::from("\"id\"");
        let mut parameters = String::from("?1");
        let mut assignments = String::new();
        for (index, field) in table.fields.iter().enumerate() {
            let field_name = quoted(field.name);
            columns.push_str(&format!(", {field_name}"));
            parameters.push_str(&format!(", ?{}", index + 2));
            if table.owner == Some(index) || table.tenant == Some(index) {
                continue;
            }
            if !assignments.is_empty() {
                assignments.push_str(", ");
            }
            assignments.push_str(&format!("{field_name} = ?{}", index + 1));
        }
        Self {
            select: format!("SELECT {columns} FROM {name} WHERE \"id\" = ?1"),
            exists: format!("SELECT EXISTS(SELECT 1 FROM {name} WHERE \"id\" = ?1)"),
            insert: format!("INSERT INTO {name} ({columns}) VALUES ({parameters})"),
            update: if assignments.is_empty() {
                None
            } else {
                Some(format!(
                    "UPDATE {name} SET {assignments} WHERE \"id\" = ?{}",
                    table.fields.len() + 1
                ))
            },
        }
    }
}

struct Schema {
    definitions: Vec<(String, String)>,
    statements: Vec<TableSql>,
    tables: &'static [Table],
    evolutions: &'static [evolution::Evolution],
    retentions: &'static [evolution::Retention],
    security_required: bool,
    version: Option<i64>,
    catalog: &'static relational::Catalog<'static>,
    application: &'static Application,
}

impl Schema {
    fn application(application: &'static Application) -> Result<Self, String> {
        let tables = application.tables;
        let mut definitions: Vec<_> = tables
            .iter()
            .map(|t| (t.name.to_owned(), canonical_schema(t)))
            .collect();
        let (indexes, version) = if application.catalog.tables.is_empty() {
            (Vec::new(), 0)
        } else {
            relational::definitions(tables, application.catalog)?
        };
        if !application.catalog.tables.is_empty() {
            for (table, spec) in tables.iter().zip(application.catalog.tables) {
                definitions
                    .iter_mut()
                    .find(|(name, _)| name == table.name)
                    .expect("validated catalog")
                    .1 = relational::table_sql(table, spec);
            }
            definitions.extend(indexes);
            definitions.push(("ral_internal_snapshots".into(),
                "CREATE TABLE \"ral_internal_snapshots\" (\"token\" TEXT PRIMARY KEY, \"query\" TEXT NOT NULL, \"authority\" TEXT NOT NULL, \"generation\" TEXT, \"rows\" TEXT NOT NULL, \"expires_at\" INTEGER NOT NULL) WITHOUT ROWID".into()));
        }
        let add = |definitions: &mut Vec<(String, String)>, name: &str, ddl: &str| {
            if !definitions.iter().any(|(existing, _)| existing == name) {
                definitions.push((name.to_owned(), ddl.to_owned()));
            }
        };
        if tables
            .iter()
            .any(|table| table.transitions.iter().any(|transition| transition.keyed))
            || !application.multi.is_empty()
        {
            add(&mut definitions, OPERATIONS_TABLE, OPERATIONS_SCHEMA);
        }
        if tables
            .iter()
            .any(|table| table.transitions.iter().any(|transition| transition.fence.is_some()))
        {
            add(&mut definitions, FENCES_TABLE, FENCES_SCHEMA);
        }
        if !application.multi.is_empty() {
            for (name, sql) in [
                (MULTI_OPERATIONS_TABLE, MULTI_OPERATIONS_SCHEMA),
                (OUTBOX_TABLE, OUTBOX_SCHEMA),
                (INBOX_TABLE, INBOX_SCHEMA),
            ] {
                add(&mut definitions, name, sql);
            }
        }
        let security_required = tables.iter().any(protected_table)
            || !application.stores.is_empty()
            || !application.queues.is_empty()
            || !application.jobs.is_empty()
            || !application.clients.is_empty()
            || !application.coordinators.is_empty()
            || !application.crypto.is_empty();
        if security_required {
            definitions.extend(security::schema().into_iter().map(|(name, sql)| (name.to_owned(), sql)));
        }
        if !application.stores.is_empty() {
            definitions.extend(
                storage::SCHEMAS
                    .iter()
                    .map(|(name, sql)| (name.to_string(), sql.to_string())),
            );
        }
        for (enabled, name, sql) in [
            (
                !application.evolutions.is_empty(),
                evolution::MIGRATIONS_TABLE,
                evolution::MIGRATIONS_SQL,
            ),
            (
                !application.evolutions.is_empty(),
                evolution::BACKFILL_TABLE,
                evolution::BACKFILL_SQL,
            ),
            (
                !application.retentions.is_empty(),
                evolution::TOMBSTONES_TABLE,
                evolution::TOMBSTONES_SQL,
            ),
        ] {
            if enabled {
                add(&mut definitions, name, sql);
            }
        }
        if application.observed.iter().any(|table| table.audit)
            || application.queues.iter().any(|queue| queue.effect.audited)
            || application
                .jobs
                .iter()
                .any(|job| job.effect.audited || job.compensation.as_ref().is_some_and(|effect| effect.audited))
        {
            add(&mut definitions, AUDIT_TABLE, AUDIT_SCHEMA);
        }
        let mut schema = Self {
            definitions,
            statements: tables.iter().map(TableSql::new).collect(),
            tables,
            evolutions: application.evolutions,
            retentions: application.retentions,
            security_required,
            version: (!application.catalog.tables.is_empty()).then_some(version),
            catalog: application.catalog,
            application,
        };
        work::extend_schema(&mut schema, application.queues, application.jobs);
        Ok(schema)
    }

    fn check(&self, connection: &Connection) -> Result<(), Failure> {
        let mut statement = connection
            .prepare_cached("SELECT type, name, tbl_name, sql FROM sqlite_schema ORDER BY name")
            .map_err(database_error)?;
        let mut rows = statement.query([]).map_err(database_error)?;
        let mut count = 0;
        let mut has_history = false;
        let mut staged_metadata = 0usize;
        while let Some(row) = rows.next().map_err(database_error)? {
            let kind: String = row.get(0).map_err(database_error)?;
            let name: String = row.get(1).map_err(database_error)?;
            let table_name: String = row.get(2).map_err(database_error)?;
            let sql: Option<String> = row.get(3).map_err(database_error)?;
            if name == evolution::HISTORY_TABLE {
                if kind != "table" || table_name != name || sql.as_deref() != Some(evolution::HISTORY_SQL) {
                    return Err(Failure::new(500, "schema_mismatch", "incompatible history metadata"));
                }
                has_history = true;
                continue;
            }
            // A previously deployed binary may continue using the unchanged
            // old tables while an explicitly declared migration stages rows.
            // Only these exact operator-owned metadata tables are tolerated;
            // once any table cuts over, ordinary schema comparison fails.
            if self.evolutions.is_empty()
                && !self.definitions.iter().any(|(defined, _)| defined == &name)
                && matches!(
                    name.as_str(),
                    evolution::MIGRATIONS_TABLE | evolution::BACKFILL_TABLE | evolution::TOMBSTONES_TABLE
                )
            {
                let ddl = match name.as_str() {
                    evolution::MIGRATIONS_TABLE => evolution::MIGRATIONS_SQL,
                    evolution::BACKFILL_TABLE => evolution::BACKFILL_SQL,
                    _ => evolution::TOMBSTONES_SQL,
                };
                if kind != "table" || table_name != name || sql.as_deref() != Some(ddl) {
                    return Err(Failure::new(
                        500,
                        "schema_mismatch",
                        "incompatible staged migration metadata",
                    ));
                }
                staged_metadata += 1;
                continue;
            }
            let expected = self.definitions.iter().find(|(expected, _)| expected == &name);
            let expected_kind = expected.map(|(_, ddl)| {
                if ddl.starts_with("CREATE TABLE") {
                    "table"
                } else {
                    "index"
                }
            });
            if Some(kind.as_str()) != expected_kind
                || (kind == "table" && table_name != name)
                || expected
                    .map(|(_, ddl)| Some(ddl.as_str()) != sql.as_deref())
                    .unwrap_or(true)
            {
                return Err(Failure::new(
                    500,
                    "schema_mismatch",
                    format!("unmanaged or incompatible schema object: {name}"),
                ));
            }
            count += 1;
        }
        if count != self.definitions.len() {
            return Err(Failure::new(
                500,
                "schema_mismatch",
                "missing application tables; run init on an empty database",
            ));
        }
        if staged_metadata != 0 {
            if staged_metadata < 2 {
                return Err(Failure::new(
                    500,
                    "schema_mismatch",
                    "incomplete staged migration metadata",
                ));
            }
            let unsafe_phases: i64 = connection
                .query_row(
                    "SELECT count(*) FROM ral_internal_migrations WHERE phase != 0",
                    [],
                    |row| row.get(0),
                )
                .map_err(database_error)?;
            let declared: i64 = connection
                .query_row("SELECT count(*) FROM ral_internal_migrations", [], |row| row.get(0))
                .map_err(database_error)?;
            if unsafe_phases != 0 || declared == 0 {
                return Err(Failure::new(
                    500,
                    "schema_mismatch",
                    "migration switched or lacks declared stages",
                ));
            }
        }
        if let Some(version) = self.version {
            let current: i64 = connection
                .query_row("PRAGMA user_version", [], |row| row.get(0))
                .map_err(database_error)?;
            if current != version {
                return Err(Failure::new(
                    500,
                    "schema_mismatch",
                    "database schema version mismatch; explicit migration required",
                ));
            }
        }
        if has_history {
            evolution::history_generation(connection)
                .map_err(|message| Failure::new(500, "schema_mismatch", message))?;
        }
        evolution::check_completed(connection, self, self.tables)
    }
}

fn open_database(path: &Path, create: bool) -> Result<Connection, Failure> {
    let mut flags = OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_NO_MUTEX;
    if create {
        flags |= OpenFlags::SQLITE_OPEN_CREATE;
    }
    let connection = Connection::open_with_flags(path, flags).map_err(database_error)?;
    connection.busy_timeout(BUSY_TIMEOUT).map_err(database_error)?;
    connection
        .execute_batch("PRAGMA trusted_schema = OFF; PRAGMA foreign_keys = ON; PRAGMA synchronous = FULL;")
        .map_err(database_error)?;
    Ok(connection)
}

fn initialize(connection: &mut Connection, schema: &Schema) -> Result<(), Failure> {
    let transaction = connection
        .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
        .map_err(database_error)?;
    let count: i64 = transaction
        .query_row("SELECT count(*) FROM sqlite_schema", [], |row| row.get(0))
        .map_err(database_error)?;
    if count == 0 {
        for (_, sql) in &schema.definitions {
            transaction.execute_batch(sql).map_err(database_error)?;
        }
        if let Some(version) = schema.version {
            transaction
                .execute_batch(&format!("PRAGMA user_version = {version}"))
                .map_err(database_error)?;
        }
        evolution::install_completed(&transaction, schema, schema.tables)?;
        storage::init(&transaction, schema.application.stores)?;
    }
    schema.check(&transaction)?;
    transaction.commit().map_err(|error| {
        Failure::new(
            500,
            "outcome_unknown",
            format!("schema commit failed; inspect database before retrying: {error}"),
        )
    })
}

struct Input<'a>(&'a [Field]);

impl<'de> DeserializeSeed<'de> for Input<'_> {
    type Value = Vec<i64>;

    fn deserialize<D: serde::Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        deserializer.deserialize_map(self)
    }
}

impl<'de> Visitor<'de> for Input<'_> {
    type Value = Vec<i64>;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("an object containing exactly the declared scalar fields")
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        let mut slots = vec![0; self.0.len()];
        let mut seen = vec![false; self.0.len()];
        while let Some(name) = map.next_key::<String>()? {
            let index = self
                .0
                .iter()
                .position(|field| field.name == name)
                .ok_or_else(|| A::Error::custom(format!("unknown field: {name}")))?;
            if seen[index] {
                return Err(A::Error::custom(format!("duplicate field: {name}")));
            }
            let value = map.next_value::<Value>()?;
            let scalar = match &self.0[index].kind {
                Kind::Int { min, max } => value.as_i64().filter(|value| value >= min && value <= max),
                Kind::Bool => value.as_bool().map(i64::from),
                Kind::Enum(cases) => value
                    .as_str()
                    .and_then(|name| cases.iter().position(|case| *case == name))
                    .map(|n| n as i64),
                _ => return Err(A::Error::custom("typed field requires typed decoder")),
            }
            .ok_or_else(|| A::Error::custom(format!("wrong kind or out-of-domain value for field: {name}")))?;
            slots[index] = scalar;
            seen[index] = true;
        }
        if let Some(index) = seen.iter().position(|present| !present) {
            return Err(A::Error::custom(format!("missing field: {}", self.0[index].name)));
        }
        Ok(slots)
    }
}

fn decode(body: &[u8], fields: &[Field]) -> Result<Vec<i64>, Failure> {
    if body.len() > BODY_LIMIT {
        return Err(Failure::new(413, "body_too_large", "request body exceeds 65536 bytes"));
    }
    let mut deserializer = serde_json::Deserializer::from_slice(body);
    let slots = Input(fields)
        .deserialize(&mut deserializer)
        .map_err(|_| Failure::new(400, "invalid_input", "request does not match the declared fields"))?;
    deserializer
        .end()
        .map_err(|_| Failure::new(400, "invalid_input", "unexpected data after request"))?;
    Ok(slots)
}

struct KeyedInput<'a>(&'a [Field]);

impl<'de> DeserializeSeed<'de> for KeyedInput<'_> {
    type Value = (String, Vec<i64>);

    fn deserialize<D: serde::Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        deserializer.deserialize_map(self)
    }
}

impl<'de> Visitor<'de> for KeyedInput<'_> {
    type Value = (String, Vec<i64>);

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("an object containing exactly key and args")
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        let mut key = None;
        let mut args = None;
        while let Some(name) = map.next_key::<String>()? {
            match name.as_str() {
                "key" => {
                    if key.is_some() {
                        return Err(A::Error::custom("duplicate field: key"));
                    }
                    let value = map.next_value::<String>()?;
                    if value.is_empty() || value.len() > 128 {
                        return Err(A::Error::custom("key must contain 1 to 128 UTF-8 bytes"));
                    }
                    key = Some(value);
                }
                "args" => {
                    if args.is_some() {
                        return Err(A::Error::custom("duplicate field: args"));
                    }
                    args = Some(map.next_value_seed(Input(self.0))?);
                }
                _ => return Err(A::Error::custom(format!("unknown field: {name}"))),
            }
        }
        Ok((
            key.ok_or_else(|| A::Error::custom("missing field: key"))?,
            args.ok_or_else(|| A::Error::custom("missing field: args"))?,
        ))
    }
}

fn decode_keyed(body: &[u8], fields: &[Field]) -> Result<(String, Vec<i64>), Failure> {
    if body.len() > BODY_LIMIT {
        return Err(Failure::new(413, "body_too_large", "request body exceeds 65536 bytes"));
    }
    let mut deserializer = serde_json::Deserializer::from_slice(body);
    let input = KeyedInput(fields).deserialize(&mut deserializer).map_err(|_| {
        Failure::new(
            400,
            "invalid_input",
            "request does not match the keyed operation schema",
        )
    })?;
    deserializer
        .end()
        .map_err(|_| Failure::new(400, "invalid_input", "unexpected data after request"))?;
    Ok(input)
}

fn validate_row(table: &Table, values: &[i64]) -> Result<(), Failure> {
    if values.len() != table.fields.len() {
        return Err(Failure::internal("row width mismatch"));
    }
    for (field, value) in table.fields.iter().zip(values) {
        let (min, max) = bounds(&field.kind);
        if *value < min || *value > max {
            return Err(Failure::new(
                500,
                "invalid_row",
                format!("field domain violated: {}", field.name),
            ));
        }
    }
    for invariant in table.invariants {
        let Check::Scalar(check) = invariant.check else {
            return Err(Failure::internal("typed invariant requires typed row"));
        };
        if !check(values) {
            return Err(Failure::new(500, "invariant_violation", invariant.name));
        }
    }
    Ok(())
}

fn row_json(table: &Table, id: i64, values: &[i64]) -> Value {
    let mut object = Map::new();
    object.insert("id".into(), Value::from(id));
    for (field, value) in table.fields.iter().zip(values) {
        let value = match &field.kind {
            Kind::Int { .. } => Value::from(*value),
            Kind::Bool => Value::from(*value == 1),
            Kind::Enum(cases) => Value::from(cases[*value as usize]),
            _ => unreachable!("typed fields cannot use scalar row serialization"),
        };
        object.insert(field.name.into(), value);
    }
    Value::Object(object)
}
/// Mandatory audit shares the fresh business write transaction.
pub(crate) fn append_audit(
    db: &Connection,
    table: &Table,
    id: i64,
    operation: &str,
    principal: Principal,
    old: Option<&[i64]>,
    new: &[i64],
    key: Option<&str>,
) -> Result<(), Failure> {
    append_audit_record(db, table, id, operation, principal, old, row_json(table, id, new), key)
}

#[allow(dead_code)] // kept for delete paths that record the old row
pub(crate) fn append_audit_deleted(
    db: &Connection,
    table: &Table,
    id: i64,
    principal: Principal,
    old: &[i64],
) -> Result<(), Failure> {
    append_audit_record(
        db,
        table,
        id,
        "delete",
        principal,
        Some(old),
        json!({"deleted":id}),
        None,
    )
}

fn append_audit_record(
    db: &Connection,
    table: &Table,
    id: i64,
    operation: &str,
    principal: Principal,
    old: Option<&[i64]>,
    new: Value,
    key: Option<&str>,
) -> Result<(), Failure> {
    append_audit_value(
        db,
        table,
        id,
        operation,
        principal,
        old.map(|values| row_json(table, id, values)),
        new,
        key,
    )
}

/// Shared mandatory writer for typed and scalar effects. Call only inside
/// the business SQLite transaction; never after commit or in the collector.
pub(crate) fn append_audit_value(
    db: &Connection,
    table: &Table,
    id: i64,
    operation: &str,
    principal: Principal,
    old: Option<Value>,
    new: Value,
    key: Option<&str>,
) -> Result<(), Failure> {
    let identity = match principal {
        Principal::Anonymous => None,
        _ => Some(security::authorize_principal(db, principal)?),
    };
    let subject = identity.map(|identity| identity.subject);
    let tenant = identity.map(|identity| identity.tenant);
    let epoch = identity.map(|identity| identity.epoch);
    let old_state = old.map(|value| value.to_string());
    db.prepare_cached(
        "INSERT INTO ral_internal_audit \
        (table_name, row_id, operation, subject, tenant, epoch, old_state, new_state, operation_key) \
        VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9)",
    )
    .map_err(database_error)?
    .execute(rusqlite::params![
        table.name,
        id,
        operation,
        subject,
        tenant,
        epoch,
        old_state,
        new.to_string(),
        key
    ])
    .map_err(database_error)?;
    Ok(())
}

fn read_row(connection: &Connection, table: &Table, sql: &TableSql, id: i64) -> Result<Vec<i64>, Failure> {
    let mut statement = connection.prepare_cached(&sql.select).map_err(database_error)?;
    let row = statement
        .query_row([id], |row| {
            (0..table.fields.len())
                .map(|index| row.get::<_, i64>(index + 1))
                .collect::<Result<Vec<_>, _>>()
        })
        .optional()
        .map_err(database_error)?
        .ok_or_else(|| Failure::new(404, "not_found", "row not found"))?;
    validate_row(table, &row)?;
    Ok(row)
}

fn require_owner(
    connection: &Connection,
    table: &Table,
    values: &[i64],
    principal: Principal,
    id: i64,
    action: &str,
) -> Result<(), Failure> {
    if protected_table(table) {
        security::authorize_access(connection, table, values, principal, id, action)?;
    }
    Ok(())
}

fn authorized_read_row(
    connection: &Connection,
    table: &Table,
    sql: &TableSql,
    id: i64,
    principal: Principal,
    action: &str,
) -> Result<Vec<i64>, Failure> {
    if protected_table(table) {
        security::authorize_principal(connection, principal)?;
    }
    let row = read_row(connection, table, sql, id)?;
    require_owner(connection, table, &row, principal, id, action)?;
    Ok(row)
}

fn create_row(
    connection: &Connection,
    table: &Table,
    sql: &TableSql,
    id: i64,
    values: &[i64],
    principal: Principal,
) -> Result<(), Failure> {
    if protected_table(table) {
        security::authorize_principal(connection, principal)?;
    }
    let exists: bool = connection
        .prepare_cached(&sql.exists)
        .map_err(database_error)?
        .query_row([id], |row| row.get(0))
        .map_err(database_error)?;
    if exists {
        authorized_read_row(connection, table, sql, id, principal, "write")?;
        return Err(Failure::new(409, "already_exists", "row already exists"));
    }
    require_owner(connection, table, values, principal, id, "write")?;
    validate_row(table, values)?;
    connection
        .prepare_cached(&sql.insert)
        .map_err(database_error)?
        .execute(params_from_iter(std::iter::once(&id).chain(values.iter())))
        .map_err(database_error)?;
    Ok(())
}

fn transition_row(
    connection: &Connection,
    table: &Table,
    sql: &TableSql,
    transition: &Transition,
    id: i64,
    params: &[i64],
    old: &[i64],
) -> Result<Vec<i64>, Failure> {
    let mut new = vec![0; old.len()];
    let Apply::Scalar(apply) = &transition.apply else {
        return Err(Failure::internal("typed transition requires typed transaction"));
    };
    apply(old, params, &mut new).map_err(|reason| Failure::new(409, "guard_rejected", reason))?;
    if table.owner.is_some_and(|index| old[index] != new[index]) {
        return Err(Failure::new(
            500,
            "immutable_owner",
            "transition changed immutable owner",
        ));
    }
    if table.tenant.is_some_and(|index| old[index] != new[index]) {
        return Err(Failure::new(
            500,
            "immutable_tenant",
            "transition changed immutable tenant",
        ));
    }
    validate_row(table, &new)?;
    if let Some(update) = &sql.update {
        let changed = connection
            .prepare_cached(update)
            .map_err(database_error)?
            .execute(params_from_iter(new.iter().chain(std::iter::once(&id))))
            .map_err(database_error)?;
        if changed != 1 {
            return Err(Failure::internal("update did not affect exactly one row"));
        }
    }
    Ok(new)
}

// Fixed-width signed scalars in descriptor order are an injective encoding of
// decoded parameters (including bools and enum ordinals), not a hash.
fn encode_params(params: &[i64]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(params.len() * 8);
    for value in params {
        bytes.extend_from_slice(&value.to_be_bytes());
    }
    bytes
}

fn keyed_transition_row(
    connection: &Connection,
    table: &Table,
    sql: &TableSql,
    transition: &Transition,
    id: i64,
    key: &str,
    params: &[i64],
    principal: Principal,
    multi_enabled: bool,
    audit: bool,
    identity: Option<&str>,
    old: Option<&[i64]>,
) -> Result<(Value, bool), Failure> {
    // Protected rows are authorized by the caller before any history lookup.
    // Public rows retain global key-conflict precedence over row existence.
    let encoded = encode_params(params);
    if multi_enabled && multi::multi_key_exists(connection, key)? {
        return Err(Failure::new(
            409,
            "key_conflict",
            "key already belongs to a different target or parameters",
        ));
    }
    let mut statement = connection
        .prepare_cached(
            "SELECT table_name, row_id, transition_name, params, output FROM ral_internal_operations WHERE key = ?1",
        )
        .map_err(database_error)?;
    let mut rows = statement.query([key]).map_err(database_error)?;
    if let Some(row) = rows.next().map_err(database_error)? {
        let stored_table: String = row.get(0).map_err(database_error)?;
        let stored_transition: String = row.get(2).map_err(database_error)?;
        let stored_params: Vec<u8> = row.get(3).map_err(database_error)?;
        if stored_table != table.name
            || row.get::<_, i64>(1).map_err(database_error)? != id
            || stored_transition != identity.unwrap_or(transition.name)
            || stored_params != encoded
        {
            return Err(Failure::new(
                409,
                "key_conflict",
                "key already belongs to a different target or parameters",
            ));
        }
        let output: String = row.get(4).map_err(database_error)?;
        return serde_json::from_str(&output)
            .map(|value| (value, false))
            .map_err(|error| Failure::internal(format!("invalid historical output: {error}")));
    }
    drop(rows);
    drop(statement);
    let loaded;
    let old = if let Some(old) = old {
        old
    } else {
        loaded = authorized_read_row(connection, table, sql, id, principal, "write")?;
        &loaded
    };
    let values = transition_row(connection, table, sql, transition, id, params, old)?;
    let output = row_json(table, id, &values);
    let serialized = serde_json::to_string(&output).map_err(|error| Failure::internal(error.to_string()))?;
    connection.prepare_cached(
        "INSERT INTO ral_internal_operations (key, table_name, row_id, transition_name, params, output) VALUES (?1, ?2, ?3, ?4, ?5, ?6)"
    ).map_err(database_error)?.execute(rusqlite::params![key, table.name, id, identity.unwrap_or(transition.name), encoded, serialized]).map_err(database_error)?;
    if audit {
        append_audit(
            connection,
            table,
            id,
            transition.name,
            principal,
            Some(old),
            &values,
            Some(key),
        )?;
    }
    Ok((output, true))
}

// Only a confirmed abort (successful rollback) or a failed BEGIN may restart.
// Every attempt rereads current rows/authorization and reevaluates the entire
// operation; failed COMMIT is outcome_unknown and is NEVER replayed.
fn transaction<T>(
    connection: &mut Option<Connection>,
    schema: &Schema,
    write: bool,
    mut operation: impl FnMut(&Connection) -> Result<T, Failure>,
) -> Result<T, Failure> {
    const MAX_ATTEMPTS: usize = 3;
    for attempt in 0..MAX_ATTEMPTS {
        let db = connection
            .as_ref()
            .ok_or_else(|| Failure::internal("missing worker connection"))?;
        if let Err(error) = db.execute_batch(if write { "BEGIN IMMEDIATE" } else { "BEGIN" }) {
            let failure = database_error(error);
            // A failed BEGIN normally leaves autocommit active. Verify it;
            // otherwise discard the connection if rollback cannot confirm abort.
            if !db.is_autocommit() {
                if let Err(rollback) = db.execute_batch("ROLLBACK") {
                    connection.take();
                    return Err(Failure::new(
                        500,
                        "outcome_unknown",
                        format!("failed BEGIN left uncertain transaction: {rollback}"),
                    ));
                }
            }
            if failure.code == "database_busy" && attempt + 1 < MAX_ATTEMPTS {
                continue;
            }
            return Err(failure);
        }
        let result = schema.check(db).and_then(|()| operation(db));
        match result {
            Err(error) => {
                if let Err(rollback) = db.execute_batch("ROLLBACK") {
                    connection.take();
                    return Err(Failure::new(
                        500,
                        "outcome_unknown",
                        format!("rollback failed; transaction outcome is unknown: {rollback}"),
                    ));
                }
                if error.code == "database_busy" && attempt + 1 < MAX_ATTEMPTS {
                    continue;
                }
                return Err(error);
            }
            Ok(value) => {
                if let Err(error) = db.execute_batch("COMMIT") {
                    connection.take();
                    return Err(if write {
                        Failure::new(
                            500,
                            "outcome_unknown",
                            format!("commit failed; outcome is unknown, request was not replayed: {error}"),
                        )
                    } else {
                        Failure::internal(format!("read transaction commit failed: {error}"))
                    });
                }
                return Ok(value);
            }
        }
    }
    unreachable!("bounded retry loop always returns on final attempt")
}

// Operations that may touch a second durability domain (e.g. staged
// filesystem publication) MUST NOT use transaction(), whose DB-only closure
// may be re-executed after a confirmed SQLite abort. No automatic retry here.
fn transaction_once<T>(
    connection: &mut Option<Connection>,
    schema: &Schema,
    write: bool,
    operation: impl FnOnce(&Connection) -> Result<T, Failure>,
) -> Result<T, Failure> {
    let db = connection
        .as_ref()
        .ok_or_else(|| Failure::internal("missing worker connection"))?;
    if let Err(error) = db.execute_batch(if write { "BEGIN IMMEDIATE" } else { "BEGIN" }) {
        let failure = database_error(error);
        if !db.is_autocommit() && db.execute_batch("ROLLBACK").is_err() {
            connection.take();
            return Err(Failure::new(
                500,
                "outcome_unknown",
                "failed BEGIN left an uncertain transaction",
            ));
        }
        return Err(failure);
    }
    match schema.check(db).and_then(|()| operation(db)) {
        Err(error) => {
            if let Err(rollback) = db.execute_batch("ROLLBACK") {
                connection.take();
                return Err(Failure::new(
                    500,
                    "outcome_unknown",
                    format!("rollback failed: {rollback}"),
                ));
            }
            Err(error)
        }
        Ok(value) => {
            if let Err(commit) = db.execute_batch("COMMIT") {
                connection.take();
                return Err(Failure::new(
                    500,
                    "outcome_unknown",
                    format!("commit failed; not retried: {commit}"),
                ));
            }
            Ok(value)
        }
    }
}

#[cfg(test)]
mod tests;
