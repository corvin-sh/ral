//! Closed relational descriptors emitted by the compiler. Identifiers never come from requests.
use super::*;

// Preserve the existing closed-input contract for every nested query/batch map.
// serde_json::Value alone silently retains only the last duplicate key.
struct StrictValue(Value);

impl<'de> serde::Deserialize<'de> for StrictValue {
    fn deserialize<D: serde::Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        decoder.deserialize_any(StrictVisitor)
    }
}

struct StrictVisitor;
impl<'de> Visitor<'de> for StrictVisitor {
    type Value = StrictValue;
    fn expecting(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str("a JSON value without duplicate object keys")
    }
    fn visit_bool<E: serde::de::Error>(self, value: bool) -> Result<Self::Value, E> {
        Ok(StrictValue(Value::Bool(value)))
    }
    fn visit_i64<E: serde::de::Error>(self, value: i64) -> Result<Self::Value, E> {
        Ok(StrictValue(Value::from(value)))
    }
    fn visit_u64<E: serde::de::Error>(self, value: u64) -> Result<Self::Value, E> {
        Ok(StrictValue(Value::from(value)))
    }
    fn visit_f64<E: serde::de::Error>(self, value: f64) -> Result<Self::Value, E> {
        serde_json::Number::from_f64(value)
            .map(|n| StrictValue(Value::Number(n)))
            .ok_or_else(|| E::custom("invalid JSON number"))
    }
    fn visit_str<E: serde::de::Error>(self, value: &str) -> Result<Self::Value, E> {
        Ok(StrictValue(Value::from(value)))
    }
    fn visit_string<E: serde::de::Error>(self, value: String) -> Result<Self::Value, E> {
        Ok(StrictValue(Value::from(value)))
    }
    fn visit_none<E: serde::de::Error>(self) -> Result<Self::Value, E> {
        Ok(StrictValue(Value::Null))
    }
    fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> {
        Ok(StrictValue(Value::Null))
    }
    fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut input: A) -> Result<Self::Value, A::Error> {
        let mut values = Vec::new();
        while let Some(value) = input.next_element::<StrictValue>()? {
            values.push(value.0);
        }
        Ok(StrictValue(Value::Array(values)))
    }
    fn visit_map<A: MapAccess<'de>>(self, mut input: A) -> Result<Self::Value, A::Error> {
        let mut values = Map::new();
        while let Some((key, value)) = input.next_entry::<String, StrictValue>()? {
            if values.contains_key(&key) {
                return Err(A::Error::custom(format!("duplicate field: {key}")));
            }
            values.insert(key, value.0);
        }
        Ok(StrictValue(Value::Object(values)))
    }
}

const MAX_SNAPSHOT_BYTES: usize = 8 * 1024 * 1024;
struct SnapshotSize(usize);
impl std::io::Write for SnapshotSize {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0 = self.0.saturating_add(bytes.len());
        if self.0 > MAX_SNAPSHOT_BYTES {
            return Err(std::io::Error::other("snapshot exceeds byte limit"));
        }
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}
pub(super) fn decode_request(body: &[u8]) -> Result<Value, Failure> {
    if body.len() > BODY_LIMIT {
        return Err(Failure::new(
            413,
            "body_too_large",
            "relational request exceeds 65536 bytes",
        ));
    }
    let mut decoder = serde_json::Deserializer::from_slice(body);
    let request = <StrictValue as serde::Deserialize>::deserialize(&mut decoder)
        .map_err(|error| Failure::new(400, "invalid_input", error.to_string()))?;
    decoder
        .end()
        .map_err(|error| Failure::new(400, "invalid_input", error.to_string()))?;
    Ok(request.0)
}

pub struct Key {
    pub fields: &'static [&'static str],
}
pub struct ForeignKey {
    pub fields: &'static [&'static str],
    pub target: &'static str,
    pub target_fields: &'static [&'static str],
}
pub struct TableSchema {
    pub name: &'static str,
    pub version: i64,
    pub uniques: &'static [Key],
    pub indexes: &'static [Key],
    pub foreign_keys: &'static [ForeignKey],
}
pub struct Catalog<'a> {
    pub tables: &'a [TableSchema],
}
#[derive(Clone, Copy, Debug)]
pub enum Cardinality {
    Many,
    Optional,
    One,
}
pub enum QueryAggregate {
    Count,
    Sum(&'static str),
}
pub struct QuerySpec {
    pub name: &'static str,
    pub table: &'static str,
    pub join: Option<&'static str>,
    pub filters: &'static [&'static str],
    pub project: &'static [&'static str],
    pub order: &'static [&'static str],
    pub limit: usize,
    pub cardinality: Cardinality,
    pub aggregate: Option<QueryAggregate>,
}
fn decode_value(field: &Field, value: &Value) -> Result<TypedValue, Failure> {
    let mut input = Map::new();
    input.insert(field.name.to_owned(), value.clone());
    let bytes = serde_json::to_vec(&input).map_err(|error| fail(error.to_string()))?;
    typed_value::decode_json(&bytes, std::slice::from_ref(field))
        .map_err(|error| fail(format!("invalid value for {}: {error}", field.name)))?
        .pop()
        .ok_or_else(|| Failure::internal("missing decoded field"))
}

fn typed_row(table: &Table, values: &[TypedValue]) -> Result<(), Failure> {
    if values.len() != table.fields.len() {
        return Err(Failure::internal("row width mismatch"));
    }
    if table.invariants.is_empty() {
        return Ok(());
    }
    let typed = typed_table(table);
    let numeric = (!typed).then(|| numeric_row(values));
    for invariant in table.invariants {
        let valid = match invariant.check {
            Check::Scalar(check) if !typed => check(numeric.as_deref().expect("scalar row")),
            Check::Typed(check) if typed => check(values),
            _ => return Err(Failure::internal("row invariant ABI mismatch")),
        };
        if !valid {
            return Err(Failure::new(500, "invariant_violation", invariant.name));
        }
    }
    Ok(())
}

fn numeric_row(values: &[TypedValue]) -> Vec<i64> {
    values
        .iter()
        .map(|value| match value {
            TypedValue::Int(n) => *n,
            TypedValue::Bool(b) => i64::from(*b),
            TypedValue::Enum(n) => *n as i64,
            _ => 0,
        })
        .collect()
}

fn row_value(table: &Table, id: i64, values: &[TypedValue]) -> Result<Value, Failure> {
    let mut object =
        typed_value::json(table.fields, values).map_err(|error| Failure::new(500, "invalid_row", error))?;
    object
        .as_object_mut()
        .expect("typed row is an object")
        .insert("id".into(), Value::from(id));
    Ok(object)
}

fn load_row(db: &Connection, table: &Table, sql: &TableSql, id: i64) -> Result<Vec<TypedValue>, Failure> {
    let mut statement = db.prepare_cached(&sql.select).map_err(database_error)?;
    let mut rows = statement.query([id]).map_err(database_error)?;
    let row = rows
        .next()
        .map_err(database_error)?
        .ok_or_else(|| Failure::new(404, "not_found", "row not found"))?;
    let values = table
        .fields
        .iter()
        .enumerate()
        .map(|(index, field)| {
            typed_value::decode_sql(row.get_ref(index + 1).map_err(database_error)?, &field.kind)
                .map_err(|error| Failure::new(500, "invalid_row", error))
        })
        .collect::<Result<Vec<_>, _>>()?;
    typed_row(table, &values)?;
    Ok(values)
}

fn sql_values(table: &Table, values: &[TypedValue]) -> Result<Vec<rusqlite::types::Value>, Failure> {
    table
        .fields
        .iter()
        .zip(values)
        .map(|(field, value)| {
            typed_value::encode_sql(value, &field.kind).map_err(|error| Failure::new(500, "invalid_row", error))
        })
        .collect()
}

fn authorize_row(
    db: &Connection,
    table: &Table,
    values: &[TypedValue],
    principal: Principal,
    id: i64,
    action: &str,
) -> Result<(), Failure> {
    if protected_table(table) {
        security::authorize_access(db, table, &numeric_row(values), principal, id, action)?;
    }
    Ok(())
}

fn columns(fields: &[&str]) -> String {
    fields.iter().map(|field| quoted(field)).collect::<Vec<_>>().join(", ")
}

pub(super) fn definitions(tables: &[Table], catalog: &Catalog) -> Result<(Vec<(String, String)>, i64), String> {
    if catalog.tables.is_empty() && tables.is_empty() {
        return Ok((Vec::new(), 0));
    }
    if catalog.tables.len() != tables.len() {
        return Err("relational catalog must describe every table".into());
    }
    let version = catalog.tables[0].version;
    if !(0..=i32::MAX as i64).contains(&version) {
        return Err("invalid schema version".into());
    }
    let mut definitions = Vec::new();
    let mut names: HashSet<String> = tables.iter().map(|table| table.name.to_ascii_lowercase()).collect();
    names.insert(OPERATIONS_TABLE.into());
    names.insert("ral_internal_snapshots".into());
    for (table, spec) in tables.iter().zip(catalog.tables) {
        if spec.name != table.name || spec.version != version {
            return Err(format!("catalog mismatch for {}", table.name));
        }
        let column = |name: &str| name == "id" || table.fields.iter().any(|field| field.name == name);
        let mut existing = HashSet::new();
        for (prefix, keys) in [("ral_unique", spec.uniques), ("ral_index", spec.indexes)] {
            for (index, key) in keys.iter().enumerate() {
                if key.fields.is_empty()
                    || key.fields.iter().any(|name| !column(name))
                    || key.fields.iter().collect::<HashSet<_>>().len() != key.fields.len()
                    || !existing.insert(key.fields)
                {
                    return Err(format!("invalid index on {}", table.name));
                }
                let name = format!("{prefix}_{}_{}", table.name, index);
                if !names.insert(name.to_ascii_lowercase()) {
                    return Err(format!("index name collides with table or another index: {name}"));
                }
                let unique = if prefix == "ral_unique" { "UNIQUE " } else { "" };
                definitions.push((
                    name.clone(),
                    format!(
                        "CREATE {unique}INDEX {} ON {} ({})",
                        quoted(&name),
                        quoted(table.name),
                        columns(key.fields)
                    ),
                ));
            }
        }
        for fk in spec.foreign_keys {
            let target = tables
                .iter()
                .find(|candidate| candidate.name == fk.target)
                .ok_or_else(|| format!("unknown referenced table {}", fk.target))?;
            let target_spec = catalog
                .tables
                .iter()
                .find(|candidate| candidate.name == fk.target)
                .ok_or("missing referenced catalog")?;
            if fk.fields.is_empty()
                || fk.fields.len() != fk.target_fields.len()
                || fk.fields.iter().any(|name| !column(name))
                || fk
                    .target_fields
                    .iter()
                    .any(|name| name != &"id" && !target.fields.iter().any(|field| field.name == *name))
                || !(fk.target_fields == ["id"] || target_spec.uniques.iter().any(|key| key.fields == fk.target_fields))
            {
                return Err(format!("invalid foreign key on {}", table.name));
            }
        }
    }
    Ok((definitions, version))
}

pub(super) fn table_sql(table: &Table, spec: &TableSchema) -> String {
    let mut sql = super::canonical_schema(table);
    if spec.foreign_keys.is_empty() {
        return sql;
    }
    sql.pop();
    for fk in spec.foreign_keys {
        sql.push_str(&format!(
            ", FOREIGN KEY ({}) REFERENCES {} ({}) ON UPDATE NO ACTION ON DELETE NO ACTION",
            columns(fk.fields),
            quoted(fk.target),
            columns(fk.target_fields)
        ));
    }
    sql.push(')');
    sql
}

fn fail(message: impl Into<String>) -> Failure {
    Failure::new(400, "invalid_input", message)
}
fn conflict(message: impl Into<String>) -> Failure {
    Failure::new(409, "conflict", message)
}
fn table_index(tables: &[Table], name: &str) -> Result<usize, Failure> {
    tables
        .iter()
        .position(|table| table.name == name)
        .ok_or_else(|| fail("unknown table"))
}
fn field_index(table: &Table, name: &str) -> Result<Option<usize>, Failure> {
    if name == "id" {
        return Ok(None);
    }
    table
        .fields
        .iter()
        .position(|field| field.name == name)
        .map(Some)
        .ok_or_else(|| fail(format!("unknown field: {name}")))
}
fn number(table: &Table, name: &str, value: &Value) -> Result<rusqlite::types::Value, Failure> {
    match field_index(table, name)? {
        None => value
            .as_i64()
            .filter(|n| *n >= 0)
            .map(rusqlite::types::Value::Integer)
            .ok_or_else(|| fail("invalid id")),
        Some(index) => {
            let field = &table.fields[index];
            let decoded = decode_value(field, value)?;
            typed_value::encode_sql(&decoded, &field.kind).map_err(fail)
        }
    }
}
fn read_values(
    db: &Connection,
    table: &Table,
    sql: &TableSql,
    id: i64,
    principal: Principal,
    action: &str,
) -> Result<Option<Vec<TypedValue>>, Failure> {
    if protected_table(table) {
        security::authorize_principal(db, principal)?;
    }
    match load_row(db, table, sql, id) {
        Ok(values) => {
            authorize_row(db, table, &values, principal, id, action)?;
            Ok(Some(values))
        }
        Err(error) if error.status == 404 => Ok(None),
        Err(error) => Err(error),
    }
}

fn authority(db: &Connection, root: &Table, joined: Option<&Table>, principal: Principal) -> Result<String, Failure> {
    if !protected_table(root) && !joined.is_some_and(protected_table) {
        return Ok("public".into());
    }
    let identity = security::authorize_principal(db, principal)?;
    Ok(json!([
        identity.subject,
        identity.tenant,
        identity.role,
        identity.epoch,
        identity.bearer,
        identity.capability
    ])
    .to_string())
}

fn generation(db: &Connection) -> Result<Option<String>, Failure> {
    evolution::history_generation(db).map_err(|message| Failure::new(500, "schema_mismatch", message))
}

// The selection is materialized under a SQLite read/write transaction before
// issuing a cursor. A continuation reads these frozen, already bounded rows,
// not a new keyset scan against potentially mutated tables.
fn qualified(name: &str, root: &Table, joined: Option<&Table>) -> Result<(&'static str, &'static str), Failure> {
    let (alias, field) = name.split_once('.').unwrap_or(("a", name));
    let (alias, table) = match alias {
        "a" => ("a", root),
        "b" => ("b", joined.ok_or_else(|| fail("join field without join"))?),
        _ => return Err(fail("unknown table alias")),
    };
    let field = match field_index(table, field)? {
        Some(index) => table.fields[index].name,
        None => "id",
    };
    Ok((alias, field))
}

fn snapshot(
    db: &Connection,
    tables: &[Table],
    catalog: &Catalog,
    principal: Principal,
    request: &Value,
    input: &Map<String, Value>,
) -> Result<(u16, Value), Failure> {
    let name = input
        .get("table")
        .and_then(Value::as_str)
        .ok_or_else(|| fail("missing table"))?;
    let index = table_index(tables, name)?;
    let table = &tables[index];
    let joined = input
        .get("join")
        .and_then(Value::as_str)
        .map(|name| table_index(tables, name))
        .transpose()?
        .map(|index| &tables[index]);
    let authority = authority(db, table, joined, principal)?;
    let generation = generation(db)?;
    let limit = input
        .get("limit")
        .and_then(Value::as_u64)
        .filter(|n| (1..=100).contains(n))
        .ok_or_else(|| fail("limit must be 1..100"))? as usize;
    let filter = input
        .get("filter")
        .and_then(Value::as_object)
        .ok_or_else(|| fail("filter must be an object"))?;
    let projection = input
        .get("project")
        .and_then(Value::as_array)
        .ok_or_else(|| fail("project must be an array"))?;
    let order = input
        .get("order")
        .and_then(Value::as_array)
        .ok_or_else(|| fail("order must be an array"))?;
    if order.is_empty() || projection.is_empty() {
        return Err(fail("projection and order must be explicit and nonempty"));
    }
    let mut sql = format!(
        "SELECT {} FROM {} AS a",
        std::iter::once("id".to_owned())
            .chain(table.fields.iter().map(|field| field.name.to_owned()))
            .map(|name| format!("a.{}", quoted(&name)))
            .collect::<Vec<_>>()
            .join(", "),
        quoted(table.name)
    );
    if let Some(other) = joined {
        let edge = catalog.tables[index]
            .foreign_keys
            .iter()
            .find(|fk| fk.target == other.name)
            .ok_or_else(|| fail("join requires a declared foreign key"))?;
        sql.push_str(&format!(" JOIN {} AS b ON ", quoted(other.name)));
        sql.push_str(
            &edge
                .fields
                .iter()
                .zip(edge.target_fields)
                .map(|(left, right)| format!("a.{} = b.{}", quoted(left), quoted(right)))
                .collect::<Vec<_>>()
                .join(" AND "),
        );
        let pivot = sql.find(" FROM ").expect("fixed query shape");
        sql.insert_str(
            pivot,
            &format!(
                ", {}",
                std::iter::once("id".to_owned())
                    .chain(other.fields.iter().map(|field| field.name.to_owned()))
                    .map(|name| format!("b.{}", quoted(&name)))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        );
    }
    let mut parameters = Vec::new();
    let mut conditions = Vec::new();
    for (name, value) in filter {
        let (alias, field) = qualified(name, table, joined)?;
        let source = if alias == "a" {
            table
        } else {
            joined.expect("validated alias")
        };
        parameters.push(number(source, field, value)?);
        conditions.push(format!("{alias}.{} = ?{}", quoted(field), parameters.len()));
    }
    if authority != "public" {
        let identity = security::authorize_principal(db, principal)?;
        for (alias, source) in [("a", Some(table)), ("b", joined)] {
            if let Some(source) = source {
                for (slot, expected) in [(source.owner, identity.subject), (source.tenant, identity.tenant)] {
                    if let Some(slot) = slot {
                        parameters.push(rusqlite::types::Value::Integer(expected));
                        conditions.push(format!(
                            "{alias}.{} = ?{}",
                            quoted(source.fields[slot].name),
                            parameters.len()
                        ));
                    }
                }
            }
        }
    }
    if !conditions.is_empty() {
        sql.push_str(" WHERE ");
        sql.push_str(&conditions.join(" AND "));
    }
    sql.push_str(" ORDER BY ");
    let mut ordered = Vec::new();
    for value in order {
        let (alias, name) = qualified(
            value.as_str().ok_or_else(|| fail("order entry must be a field"))?,
            table,
            joined,
        )?;
        let source = if alias == "a" {
            table
        } else {
            joined.expect("validated join")
        };
        if let Some(slot) = field_index(source, name)? {
            if !matches!(
                source.fields[slot].kind,
                Kind::Int { .. } | Kind::Bool | Kind::Enum(_) | Kind::Decimal { .. }
            ) {
                return Err(fail("ordering this typed field is not supported"));
            }
        }
        ordered.push(format!("{alias}.{} ASC", quoted(name)));
    }
    ordered.push("a.\"id\" ASC".into());
    if joined.is_some() {
        ordered.push("b.\"id\" ASC".into());
    }
    sql.push_str(&ordered.join(", "));
    sql.push_str(" LIMIT 1001");
    let names = projection
        .iter()
        .map(|entry| entry.as_str().ok_or_else(|| fail("project entry must be a field")))
        .collect::<Result<Vec<_>, _>>()?;
    for name in &names {
        qualified(name, table, joined)?;
    }
    let mut statement = db.prepare_cached(&sql).map_err(database_error)?;
    let mut rows = statement.query(params_from_iter(&parameters)).map_err(database_error)?;
    let mut output = Vec::new();
    let mut provenance = Vec::new();
    let mut size = SnapshotSize(0);
    let mut aggregate_count = 0i64;
    let mut aggregate_sum = 0i64;
    let aggregate = input.get("aggregate").and_then(Value::as_object);
    if input.contains_key("aggregate") && aggregate.is_none() {
        return Err(fail("aggregate must be an object"));
    }
    let aggregate_field = aggregate.and_then(|a| a.get("field")).and_then(Value::as_str);
    let aggregate_op = aggregate.and_then(|a| a.get("op")).and_then(Value::as_str);
    if let Some(a) = aggregate {
        if a.len() != if aggregate_op == Some("sum") { 2 } else { 1 }
            || !matches!(aggregate_op, Some("count" | "sum"))
            || (aggregate_op == Some("sum")
                && !names.contains(&aggregate_field.ok_or_else(|| fail("sum field required"))?))
        {
            return Err(fail("invalid aggregate; sum field must be projected"));
        }
    }
    if let Some(name) = aggregate_field {
        let (alias, field) = qualified(name, table, joined)?;
        let source = if alias == "a" {
            table
        } else {
            joined.expect("validated join")
        };
        if let Some(slot) = field_index(source, field)? {
            if !matches!(source.fields[slot].kind, Kind::Int { .. }) {
                return Err(fail("sum requires integer field"));
            }
        }
    }
    while let Some(row) = rows.next().map_err(database_error)? {
        if output.len() == 1000 {
            return Err(fail("snapshot exceeds 1000 rows; narrow the filter"));
        }
        let id: i64 = row.get(0).map_err(database_error)?;
        let values = table
            .fields
            .iter()
            .enumerate()
            .map(|(n, field)| {
                typed_value::decode_sql(row.get_ref(n + 1).map_err(database_error)?, &field.kind)
                    .map_err(|error| Failure::new(500, "invalid_row", error))
            })
            .collect::<Result<Vec<_>, _>>()?;
        typed_row(table, &values)?;
        authorize_row(db, table, &values, principal, id, "read")?;
        let root = row_value(table, id, &values)?;
        let (linked, linked_id) = if let Some(other) = joined {
            let start = table.fields.len() + 1;
            let target_id: i64 = row.get(start).map_err(database_error)?;
            let values = other
                .fields
                .iter()
                .enumerate()
                .map(|(n, field)| {
                    typed_value::decode_sql(row.get_ref(start + n + 1).map_err(database_error)?, &field.kind)
                        .map_err(|error| Failure::new(500, "invalid_row", error))
                })
                .collect::<Result<Vec<_>, _>>()?;
            typed_row(other, &values)?;
            authorize_row(db, other, &values, principal, target_id, "read")?;
            (Some(row_value(other, target_id, &values)?), Some(target_id))
        } else {
            (None, None)
        };
        provenance.push(json!([id, linked_id]));
        let mut selected = Map::new();
        for name in &names {
            let (alias, field) = qualified(name, table, joined)?;
            let record = if alias == "a" {
                &root
            } else {
                linked.as_ref().expect("validated join")
            };
            selected.insert((*name).into(), record[field].clone());
        }
        aggregate_count += 1;
        if let Some(field) = aggregate_field {
            let delta = selected[field]
                .as_i64()
                .ok_or_else(|| fail("sum requires integer field"))?;
            aggregate_sum = aggregate_sum
                .checked_add(delta)
                .ok_or_else(|| fail("aggregate sum exceeds i64"))?;
        }
        serde_json::to_writer(&mut size, &selected)
            .map_err(|_| fail("snapshot exceeds 8 MiB; narrow the projection or filter"))?;
        output.push(Value::Object(selected));
    }
    let aggregate_result = match aggregate_op {
        Some("count") => Some(Value::from(aggregate_count)),
        Some("sum") => Some(Value::from(aggregate_sum)),
        _ => None,
    };
    let count = output.len();
    let page = output.iter().take(limit).cloned().collect::<Vec<_>>();
    if count <= limit {
        return Ok((
            200,
            json!({"rows":page,"cursor":null,"total":count,"aggregate":aggregate_result}),
        ));
    }
    db.execute(
        "DELETE FROM ral_internal_snapshots WHERE expires_at <= unixepoch('now')",
        [],
    )
    .map_err(database_error)?;
    let active: i64 = db
        .query_row("SELECT count(*) FROM ral_internal_snapshots", [], |row| row.get(0))
        .map_err(database_error)?;
    if active >= 100 {
        return Err(Failure::new(
            503,
            "snapshot_capacity",
            "too many active snapshots; wait for expiry",
        ));
    }
    let token: String = db
        .query_row("SELECT lower(hex(randomblob(24)))", [], |row| row.get(0))
        .map_err(database_error)?;
    let query = serde_json::to_string(request).map_err(|error| Failure::internal(error.to_string()))?;
    db.execute("INSERT INTO ral_internal_snapshots (token, query, authority, generation, rows, expires_at) VALUES (?1, ?2, ?3, ?4, ?5, unixepoch('now') + 86400)",
        rusqlite::params![token, query, authority, generation,
            json!({"rows":output,"sources":provenance,"aggregate":aggregate_result}).to_string()]).map_err(database_error)?;
    Ok((
        200,
        json!({"rows":page,"cursor":format!("{token}.{limit}"),"total":count,"aggregate":aggregate_result}),
    ))
}

pub(super) fn execute_query(
    db: &Connection,
    tables: &[Table],
    schema: &Schema,
    catalog: &Catalog,
    principal: Principal,
    request: &Value,
    presented: Option<&str>,
) -> Result<(u16, Value), Failure> {
    let input = request.as_object().ok_or_else(|| fail("query must be an object"))?;
    if input.keys().any(|key| {
        ![
            "table",
            "filter",
            "project",
            "order",
            "limit",
            "cursor",
            "join",
            "aggregate",
        ]
        .contains(&key.as_str())
    }) {
        return Err(fail("unknown query field"));
    }
    if input.contains_key("join") && input.get("join").and_then(Value::as_str).is_none() {
        return Err(fail("join must name a table"));
    }
    let index = table_index(
        tables,
        input
            .get("table")
            .and_then(Value::as_str)
            .ok_or_else(|| fail("missing table"))?,
    )?;
    let root = &tables[index];
    let linked_index = input
        .get("join")
        .and_then(Value::as_str)
        .map(|name| table_index(tables, name))
        .transpose()?;
    let joined = linked_index.map(|index| &tables[index]);
    // Check live principal BEFORE looking up a frozen cursor, and bind the
    // cursor to all current authority attributes, not just numeric subject.
    let live_authority = authority(db, root, joined, principal)?;
    evolution::require_generation(db, presented)?;
    if let Some(cursor) = input.get("cursor").and_then(Value::as_str) {
        let (token, position) = cursor.split_once('.').ok_or_else(|| fail("invalid cursor"))?;
        if token.len() != 48 || !token.bytes().all(|c| c.is_ascii_hexdigit()) {
            return Err(fail("invalid cursor"));
        }
        let position = position.parse::<usize>().map_err(|_| fail("invalid cursor offset"))?;
        let mut canonical = request.clone();
        canonical
            .as_object_mut()
            .expect("validated query object")
            .remove("cursor");
        let query = serde_json::to_string(&canonical).map_err(|error| Failure::internal(error.to_string()))?;
        let record: Option<(String, String, Option<String>, String)> = db.query_row(
            "SELECT query, authority, generation, rows FROM ral_internal_snapshots WHERE token = ?1 AND expires_at > unixepoch('now')",
            [token], |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?))).optional().map_err(database_error)?;
        let (expected, authority, frozen_generation, serialized) = record.ok_or_else(|| fail("unknown cursor"))?;
        if expected != query || authority != live_authority {
            return Err(fail("cursor is bound to another query or authority"));
        }
        if frozen_generation != generation(db)? {
            return Err(Failure::new(
                409,
                "history_mismatch",
                "cursor belongs to another database history",
            ));
        }
        let frozen: Value = serde_json::from_str(&serialized).map_err(|error| Failure::internal(error.to_string()))?;
        let rows = frozen["rows"]
            .as_array()
            .ok_or_else(|| Failure::internal("invalid frozen query rows"))?;
        let sources = frozen["sources"]
            .as_array()
            .filter(|values| values.len() == rows.len())
            .ok_or_else(|| Failure::internal("invalid frozen query provenance"))?;
        let aggregate = &frozen["aggregate"];
        let limit = input
            .get("limit")
            .and_then(Value::as_u64)
            .filter(|n| (1..=100).contains(n))
            .ok_or_else(|| fail("invalid limit"))? as usize;
        if position >= rows.len() || position % limit != 0 {
            return Err(fail("invalid cursor offset"));
        }
        if live_authority != "public" {
            // Recheck ALL sources before disclosing even a count/aggregate; the
            // current policy may differ from the policy at materialization.
            for source in sources {
                let pair = source
                    .as_array()
                    .filter(|parts| parts.len() == 2)
                    .ok_or_else(|| Failure::internal("invalid frozen source"))?;
                let id = pair[0]
                    .as_i64()
                    .filter(|id| *id >= 0)
                    .ok_or_else(|| Failure::internal("invalid frozen root id"))?;
                if protected_table(root) {
                    let values = load_row(db, root, &schema.statements[index], id).map_err(stale_or)?;
                    authorize_row(db, root, &values, principal, id, "read")?;
                }
                if let Some(other_index) = linked_index {
                    let other = &tables[other_index];
                    let linked = pair[1]
                        .as_i64()
                        .filter(|id| *id >= 0)
                        .ok_or_else(|| Failure::internal("invalid frozen join id"))?;
                    if protected_table(other) {
                        let values = load_row(db, other, &schema.statements[other_index], linked).map_err(stale_or)?;
                        authorize_row(db, other, &values, principal, linked, "read")?;
                    }
                } else if !pair[1].is_null() {
                    return Err(Failure::internal("unexpected frozen join id"));
                }
            }
        }
        let end = rows.len().min(position + limit);
        return Ok((
            200,
            json!({"rows":&rows[position..end],"cursor":if end < rows.len() { Some(format!("{token}.{end}")) } else { None },"total":rows.len(),"aggregate":aggregate}),
        ));
    }
    if input.contains_key("cursor") && !input["cursor"].is_null() {
        return Err(fail("cursor must be a string or null"));
    }
    let mut canonical = request.clone();
    canonical
        .as_object_mut()
        .expect("validated query object")
        .remove("cursor");
    snapshot(db, tables, catalog, principal, &canonical, input)
}

fn stale_or(error: Failure) -> Failure {
    if error.status == 404 {
        Failure::new(
            409,
            "snapshot_stale",
            "a protected snapshot source is no longer present",
        )
    } else {
        error
    }
}
/// Source-declared query: request selects *only* typed values and an optional
/// continuation. SQL identifiers, sort order, join and result shape come from
/// the compiled descriptor; dynamic /query remains a separately bounded API.
pub(super) fn execute_declared_query(
    db: &Connection,
    tables: &[Table],
    schema: &Schema,
    catalog: &Catalog,
    principal: Principal,
    descriptor: &QuerySpec,
    request: &Value,
    presented: Option<&str>,
) -> Result<(u16, Value), Failure> {
    let input = request
        .as_object()
        .ok_or_else(|| fail("declared query requires an object"))?;
    if input.keys().any(|name| !["args", "cursor"].contains(&name.as_str())) {
        return Err(fail("unknown declared query field"));
    }
    let args = input
        .get("args")
        .and_then(Value::as_object)
        .ok_or_else(|| fail("query args must be an object"))?;
    if args.len() != descriptor.filters.len() || descriptor.filters.iter().any(|name| !args.contains_key(*name)) {
        return Err(fail("query arguments differ from compiled filter"));
    }
    let table = tables
        .iter()
        .find(|table| table.name == descriptor.table)
        .ok_or_else(|| Failure::internal("declared query table missing"))?;
    let joined = descriptor
        .join
        .map(|name| {
            tables
                .iter()
                .find(|table| table.name == name)
                .ok_or_else(|| Failure::internal("declared query join missing"))
        })
        .transpose()?;
    let mut filtered = Map::new();
    for name in descriptor.filters {
        let (alias, field) = qualified(name, table, joined)?;
        let source = if alias == "a" {
            table
        } else {
            joined.expect("validated join")
        };
        let value = args.get(*name).expect("checked query argument");
        number(source, field, value)?;
        filtered.insert((*name).to_owned(), value.clone());
    }
    let mut fixed = json!({
        "table": descriptor.table, "filter": filtered, "project": descriptor.project,
        "order": descriptor.order, "limit": descriptor.limit,
    });
    if let Some(join) = descriptor.join {
        fixed["join"] = Value::from(join);
    }
    if let Some(cursor) = input.get("cursor") {
        fixed["cursor"] = cursor.clone();
    }
    if let Some(aggregate) = &descriptor.aggregate {
        fixed["aggregate"] = match aggregate {
            QueryAggregate::Count => json!({"op":"count"}),
            QueryAggregate::Sum(field) => json!({"op":"sum","field":field}),
        };
    }
    let (_, result) = execute_query(db, tables, schema, catalog, principal, &fixed, presented)?;
    if matches!(descriptor.cardinality, Cardinality::Many) {
        return Ok((200, result));
    }
    let total = result["total"]
        .as_u64()
        .ok_or_else(|| Failure::internal("invalid declared query count"))?;
    if total > 1 {
        return Err(conflict("declared query cardinality exceeded"));
    }
    if total == 0 && matches!(descriptor.cardinality, Cardinality::One) {
        return Err(Failure::new(404, "not_found", "exactly one result required"));
    }
    let row = result["rows"]
        .as_array()
        .and_then(|rows| rows.first())
        .cloned()
        .unwrap_or(Value::Null);
    Ok((200, json!({"value": row})))
}

pub(super) fn execute_batch(
    db: &Connection,
    tables: &[Table],
    schema: &Schema,
    principal: Principal,
    request: &Value,
    presented: Option<&str>,
) -> Result<(u16, Value), Failure> {
    let items = request
        .as_object()
        .and_then(|object| {
            if object.len() == 1 {
                object.get("operations")
            } else {
                None
            }
        })
        .and_then(Value::as_array)
        .filter(|list| !list.is_empty() && list.len() <= 100)
        .ok_or_else(|| fail("batch needs 1..100 operations"))?;
    // Admit the complete batch only after checking current authority for all
    // pre-existing resources and proposed rows; no historical response or
    // application effect occurs until generation admission succeeds.
    for item in items {
        let operation = item.as_object().ok_or_else(|| fail("operation must be an object"))?;
        let index = table_index(
            tables,
            operation
                .get("table")
                .and_then(Value::as_str)
                .ok_or_else(|| fail("missing table"))?,
        )?;
        let table = &tables[index];
        if table.transitions.iter().any(|action| action.fence.is_some())
            && !matches!(
                operation.get("kind").and_then(Value::as_str),
                Some("create" | "create_if_absent" | "exists" | "get")
            )
        {
            return Err(Failure::new(
                409,
                "fence_required",
                "relational batch cannot mutate a fenced table without a coordinator lease",
            ));
        }
        if !protected_table(table) {
            continue;
        }
        security::authorize_principal(db, principal)?;
        let id = operation
            .get("id")
            .and_then(Value::as_i64)
            .filter(|id| *id >= 0)
            .ok_or_else(|| fail("invalid row id"))?;
        let old = read_values(
            db,
            table,
            &schema.statements[index],
            id,
            principal,
            if matches!(operation.get("kind").and_then(Value::as_str), Some("get" | "exists")) {
                "read"
            } else {
                "write"
            },
        )?;
        if old.is_none()
            && matches!(
                operation.get("kind").and_then(Value::as_str),
                Some("create" | "create_if_absent" | "upsert")
            )
        {
            let values = operation
                .get("values")
                .and_then(Value::as_object)
                .ok_or_else(|| fail("new row requires values"))?;
            let proposed = table
                .fields
                .iter()
                .map(|field| decode_value(field, values.get(field.name).ok_or_else(|| fail("full row required"))?))
                .collect::<Result<Vec<_>, _>>()?;
            authorize_row(db, table, &proposed, principal, id, "write")?;
        }
    }
    evolution::require_generation(db, presented)?;
    let has_foreign_keys = schema.catalog.tables.iter().any(|table| !table.foreign_keys.is_empty());
    if has_foreign_keys {
        db.execute_batch("PRAGMA defer_foreign_keys = ON")
            .map_err(database_error)?;
    }
    let mut results = Vec::with_capacity(items.len());
    for item in items {
        let operation = item.as_object().ok_or_else(|| fail("operation must be an object"))?;
        if operation
            .keys()
            .any(|name| !["table", "id", "kind", "values", "expect"].contains(&name.as_str()))
        {
            return Err(fail("unknown operation field"));
        }
        let index = table_index(
            tables,
            operation
                .get("table")
                .and_then(Value::as_str)
                .ok_or_else(|| fail("missing table"))?,
        )?;
        let table = &tables[index];
        let sql = &schema.statements[index];
        let id = operation
            .get("id")
            .and_then(Value::as_i64)
            .filter(|n| *n >= 0)
            .ok_or_else(|| fail("id must be nonnegative i64"))?;
        let kind = operation
            .get("kind")
            .and_then(Value::as_str)
            .ok_or_else(|| fail("missing operation kind"))?;
        let values = operation
            .get("values")
            .map(|value| value.as_object().ok_or_else(|| fail("values must be an object")))
            .transpose()?;
        let expected = operation
            .get("expect")
            .map(|value| value.as_object().ok_or_else(|| fail("expect must be an object")))
            .transpose()?;
        let old = read_values(
            db,
            table,
            sql,
            id,
            principal,
            if kind == "exists" || kind == "get" {
                "read"
            } else {
                "write"
            },
        )?;
        if kind == "exists" || kind == "get" {
            if values.is_some() || expected.is_some() {
                return Err(fail("read forbids values and expect"));
            }
            if kind == "exists" {
                results.push(json!({"exists":old.is_some()}));
            } else {
                results.push(
                    json!({"found":old.is_some(),"row":old.as_ref().map(|row| row_value(table, id, row)).transpose()?}),
                );
            }
            continue;
        }
        if kind == "delete" {
            if values.is_some() {
                return Err(fail("delete forbids values"));
            }
            let old = old.ok_or_else(|| Failure::new(404, "not_found", "row not found"))?;
            check_expected(table, &old, expected)?;
            db.execute(&format!("DELETE FROM {} WHERE \"id\" = ?1", quoted(table.name)), [id])
                .map_err(database_error)?;
            if schema
                .application
                .observed
                .get(index)
                .is_some_and(|setting| setting.audit)
            {
                append_audit_value(
                    db,
                    table,
                    id,
                    "delete",
                    principal,
                    Some(row_value(table, id, &old)?),
                    json!({"deleted":id}),
                    None,
                )?;
            }
            results.push(json!({"deleted":id}));
            continue;
        }
        let values = values.ok_or_else(|| fail("values required"))?;
        if ![
            "create",
            "create_if_absent",
            "upsert",
            "replace",
            "patch",
            "conditional",
            "increment",
            "cas",
            "versioned",
        ]
        .contains(&kind)
        {
            return Err(fail("unknown mutation kind"));
        }
        if matches!(kind, "create" | "create_if_absent" | "upsert" | "replace") && values.len() != table.fields.len() {
            return Err(fail("full row required"));
        }
        if matches!(kind, "create" | "create_if_absent") && expected.is_some() {
            return Err(fail("creation forbids expect"));
        }
        if old.is_none() && expected.is_some() {
            return Err(fail("cannot compare absent row"));
        }
        if kind == "create_if_absent" {
            if let Some(old) = &old {
                for (name, value) in values {
                    let slot = field_index(table, name)?.ok_or_else(|| fail("cannot set implicit id"))?;
                    if old[slot] != decode_value(&table.fields[slot], value)? {
                        return Err(conflict("existing row differs from create_if_absent values"));
                    }
                }
                results.push(json!({"created":false,"row":row_value(table, id, old)?}));
                continue;
            }
        }
        if kind == "create" && old.is_some() {
            return Err(conflict("row already exists"));
        }
        if old.is_none() && !matches!(kind, "create" | "create_if_absent" | "upsert") {
            return Err(Failure::new(404, "not_found", "row not found"));
        }
        if matches!(kind, "conditional" | "cas" | "versioned") && expected.is_none_or(Map::is_empty) {
            return Err(fail("nonempty expected values required"));
        }
        if kind == "versioned" && !expected.expect("checked above").contains_key("revision") {
            return Err(fail("versioned update requires expected revision"));
        }
        if let Some(old) = &old {
            check_expected(table, old, expected)?;
        }
        let mut next = match &old {
            Some(row) => row.clone(),
            None => table
                .fields
                .iter()
                .map(|field| decode_value(field, values.get(field.name).ok_or_else(|| fail("full row required"))?))
                .collect::<Result<Vec<_>, _>>()?,
        };
        if kind == "increment" && values.is_empty() {
            return Err(fail("increment requires at least one field"));
        }
        if let Some(previous) = &old {
            for (name, value) in values {
                let slot = field_index(table, name)?.ok_or_else(|| fail("cannot update implicit id"))?;
                if table.owner == Some(slot) || table.tenant == Some(slot) {
                    if decode_value(&table.fields[slot], value)? != previous[slot] {
                        return Err(fail("immutable owner or tenant field"));
                    }
                    continue;
                }
                if kind == "increment" {
                    if !matches!(table.fields[slot].kind, Kind::Int { .. }) {
                        return Err(fail("increment requires numeric field"));
                    }
                    let increment = value.as_i64().ok_or_else(|| fail("increment must be i64"))?;
                    let TypedValue::Int(current) = &next[slot] else {
                        return Err(Failure::internal("integer field has wrong ABI"));
                    };
                    let updated = current
                        .checked_add(increment)
                        .ok_or_else(|| conflict("increment overflow"))?;
                    let (min, max) = bounds(&table.fields[slot].kind);
                    if updated < min || updated > max {
                        return Err(conflict("increment outside range"));
                    }
                    next[slot] = TypedValue::Int(updated);
                } else {
                    next[slot] = decode_value(&table.fields[slot], value)?;
                }
            }
        }
        if kind == "versioned" {
            let slot = field_index(table, "revision")?.ok_or_else(|| fail("revision must be a field"))?;
            if !matches!(table.fields[slot].kind, Kind::Int { .. }) {
                return Err(fail("revision requires an integer field"));
            }
            if values.contains_key("revision") {
                return Err(fail("version is managed by update"));
            }
            let previous = match &next[slot] {
                TypedValue::Int(n) => *n,
                _ => return Err(Failure::internal("revision has wrong ABI")),
            };
            let revision = previous.checked_add(1).ok_or_else(|| conflict("version overflow"))?;
            if revision > bounds(&table.fields[slot].kind).1 {
                return Err(conflict("version outside range"));
            }
            next[slot] = TypedValue::Int(revision);
        }
        for protected in [table.owner, table.tenant].into_iter().flatten() {
            if old.as_ref().is_some_and(|old| old[protected] != next[protected]) {
                return Err(fail("immutable owner or tenant"));
            }
        }
        typed_row(table, &next)?;
        authorize_row(db, table, &next, principal, id, "write")?;
        let mut encoded = sql_values(table, &next)?;
        if old.is_some() {
            if let Some(update) = &sql.update {
                encoded.push(rusqlite::types::Value::Integer(id));
                if db
                    .prepare_cached(update)
                    .map_err(database_error)?
                    .execute(params_from_iter(&encoded))
                    .map_err(database_error)?
                    != 1
                {
                    return Err(Failure::internal("update cardinality changed"));
                }
            }
        } else {
            encoded.insert(0, rusqlite::types::Value::Integer(id));
            db.prepare_cached(&sql.insert)
                .map_err(database_error)?
                .execute(params_from_iter(&encoded))
                .map_err(database_error)?;
        }
        let result = row_value(table, id, &next)?;
        if schema
            .application
            .observed
            .get(index)
            .is_some_and(|setting| setting.audit)
        {
            append_audit_value(
                db,
                table,
                id,
                kind,
                principal,
                old.as_ref().map(|row| row_value(table, id, row)).transpose()?,
                result.clone(),
                None,
            )?;
        }
        if kind == "create_if_absent" {
            results.push(json!({"created":true,"row":result}));
        } else {
            results.push(result);
        }
    }
    if has_foreign_keys {
        let invalid: Option<(String, i64)> = db
            .query_row("PRAGMA foreign_key_check", [], |row| Ok((row.get(0)?, row.get(1)?)))
            .optional()
            .map_err(database_error)?;
        if invalid.is_some() {
            return Err(Failure::new(
                409,
                "constraint_conflict",
                "batch violates a declared foreign key",
            ));
        }
    }
    Ok((200, json!({"results":results})))
}

fn check_expected(table: &Table, old: &[TypedValue], expected: Option<&Map<String, Value>>) -> Result<(), Failure> {
    if let Some(expected) = expected {
        for (name, value) in expected {
            let index = field_index(table, name)?.ok_or_else(|| fail("id is not an expected field"))?;
            if old[index] != decode_value(&table.fields[index], value)? {
                return Err(conflict("compare-and-swap condition failed"));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
